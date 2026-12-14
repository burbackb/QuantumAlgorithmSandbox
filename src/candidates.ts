import { evaluateState, maxStateQubits, parseQSpec } from './qspec.ts'
import type { Operation } from './qspec.ts'
import { applyLocal, applyOracle, multiply, one, toMatrix, zero } from './shadow.ts'
import type { Complex } from './shadow.ts'

import { Reader, expression, evaluate, builtins } from './specLanguage.ts'
import type { Expr, Helper } from './specLanguage.ts'
import { acceptsAnswer, representativeOracle } from './problems.ts'
import type { Problem } from './problems.ts'

type Statement = { kind: 'assign' | 'sample'; name: string; expr: Expr }
  | { kind: 'return'; expr: Expr } | { kind: 'if'; expr: Expr; body: Statement[] }
function statements(p: Reader): Statement[] {
  p.need('{')
  const result: Statement[] = []
  while (!p.eat('}')) {
    if (p.eat('if')) result.push({ kind: 'if', expr: expression(p), body: statements(p) })
    else if (p.eat('return')) result.push({ kind: 'return', expr: expression(p) })
    else {
      const name = p.name()
      p.need('=')
      const kind = p.eat('sample') ? 'sample' : 'assign'
      result.push({ kind, name, expr: expression(p) })
    }
  }
  return result
}

const sameWires = (a: string[], b: string[]) => a.length === b.length && a.every((wire, i) => wire === b[i])

// Query / phase-on-zero / inverse query puts a phase on label equality.
// Every nonzero basis index must receive the same phase for arbitrary relabelings.
function equalityPhase(ops: Operation[], i: number) {
  const first = ops[i].query!
  const phase = ops[i + 1]
  const undo = ops[i + 2]?.query
  if (!phase?.unitary || !undo || first.oracle !== undo.oracle || !sameWires(first.address, undo.address)
    || !sameWires(first.target, undo.target) || !sameWires(phase.wires, first.target)) return false
  const matrix = toMatrix(phase.unitary)
  const [re, im] = matrix[1][1]
  return matrix.every((row, r) => row.every(([a, b], c) => r === c ? r === 0 || (a === re && b === im) : a === 0 && b === 0))
}

function invariantUnderRelabeling(ops: Operation[]) {
  const clean = new Set<string>()
  let target: string[] | undefined
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i]
    if (op.gate === 'barrier') continue
    if (op.query && !target) {
      target = op.query.target
      if (!target.every(w => clean.has(w))) return false
    } else if (op.query) {
      if (!sameWires(op.query.target, target!) || !equalityPhase(ops, i)) return false
      i += 2
    } else {
      if (op.wires.some(w => target?.includes(w))) return false
      const freshZero = op.preparation?.kind === 'ket' && /^0+$/.test(op.preparation.bits)
      for (const wire of op.wires) {
        if (freshZero) clean.add(wire)
        else clean.delete(wire)
      }
    }
  }
  return true
}

function compileKernel(definitions: string, body: string, oracle: string, problem: Problem) {
  const context = new Map([[oracle, representativeOracle(problem, problem.instances[0])]])
  const program = parseQSpec(definitions + '\n' + body, context)
  const readout = program.operations.at(-1)
  if (!readout?.readout || program.operations.slice(0, -1).some(op => op.readout))
    throw new Error('End the quantum block with one readout <register> as UInt<width>.')
  const width = readout.wires.length
  const n = program.wires.length
  if (n > maxStateQubits) throw new Error(`Quantum samples support up to ${maxStateQubits} qubits.`)
  const initial = Array<Complex>(2 ** n).fill(zero)
  initial[0] = one
  const prepared = new Set<string>()
  const invariant = invariantUnderRelabeling(program.operations)
  let calls = 0
  let readBits: number[] = []
  const steps: ((state: Complex[], instance: number) => Complex[])[] = []
  const shift = (wire: string) => n - 1 - program.wires.indexOf(wire)
  const bits = (index: number, shifts: number[]) => shifts.reduce((v, s) => (v << 1) | ((index >> s) & 1), 0)
  for (let i = 0; i < program.operations.length; i++) {
    const op = program.operations[i]
    const { wires } = op
    const shifts = wires.map(shift)
    if (op.preparation) {
      if (wires.some(w => prepared.has(w))) throw new Error('Each sample wire can be prepared once.')
      const amplitudes = evaluateState(op.preparation)
      wires.forEach(w => prepared.add(w))
      const mask = shifts.reduce((v, s) => v | (1 << s), 0)
      steps.push(state => state.map((_, j) => multiply(state[j & ~mask], amplitudes[bits(j, shifts)])))
    } else if (op.query) {
      const { address, target } = op.query
      if (op.query.oracle !== oracle) throw new Error(`Expected a query to ${oracle}.`)
      if (2 ** address.length !== problem.size || 2 ** target.length < problem.labels)
        throw new Error('Oracle registers must match the input width and hold every output label.')
      calls++
      const addressBits = address.map(shift)
      const targetBits = target.map(shift)
      steps.push((state, instance) => applyOracle(state, addressBits, targetBits, representativeOracle(problem, instance)))
    } else if (op.readout) {
      if (wires.length !== width || wires.some(w => !prepared.has(w))) throw new Error('Readout width and prepared register must agree.')
      readBits = shifts
    } else if (op.unitary) {
      const matrix = toMatrix(op.unitary)
      const rows = wires.map(w => program.wires.indexOf(w))
      steps.push(state => applyLocal(state, matrix, rows, n))
    } else if (op.gate !== 'barrier') throw new Error('Quantum samples support state preparation, unitary gates, queries and a final readout.')
  }
  return { calls, invariant, distribution(instance: number) {
    const state = steps.reduce((state, step) => step(state, instance), initial)
    const probabilities = Array<number>(2 ** width).fill(0)
    state.forEach(([re, im], i) => { probabilities[bits(i, readBits)] += re * re + im * im })
    if (Math.abs(probabilities.reduce((a, b) => a + b, 0) - 1) > 1e-8 || probabilities.some(v => !Number.isFinite(v)))
      throw new Error('Sample probabilities do not sum to one.')
    return probabilities
  } }
}

export function parseCandidate(source: string) {
  const p = new Reader(source)
  while (p.word && !['quantum', 'classical', 'candidate'].includes(p.word)) p.pos++
  const definitions = source.slice(0, p.offset)
  const kernels = new Map<string, { param: string; body: string }>()
  const helpers = new Map<string, Helper>()
  while (p.word === 'quantum' || p.word === 'classical') {
    const quantum = p.eat('quantum')
    if (!quantum) p.need('classical')
    const name = p.name()
    if (kernels.has(name) || helpers.has(name) || builtins.has(name)) p.fail(`Duplicate function ${name}.`)
    p.need('(')
    const param = p.name()
    if (quantum) {
      p.need(')')
      kernels.set(name, { param, body: p.blockSource() })
    } else {
      p.need(':')
      const type = /^UInt([1-9]\d*)$/.exec(p.name())
      if (!type || Number(type[1]) > 53) p.fail('Expected a UInt width from 1 to 53.')
      p.sequence([')', '{', 'return'])
      helpers.set(name, { params: [param], width: Number(type![1]), expr: expression(p) })
      p.need('}')
    }
  }
  p.need('candidate')
  const name = p.name()
  p.need('for')
  const target = p.name()
  const body = statements(p)
  if (p.word) p.fail('Unexpected text after the candidate.')
  return { name, target, definitions, kernels, helpers, body }
}

function requireTarget(candidate: ReturnType<typeof parseCandidate>, problem: Problem) {
  if (candidate.target !== problem.name) throw new Error(`${candidate.name} targets ${candidate.target}, expected ${problem.name}.`)
  const prelude = parseQSpec(candidate.definitions)
  if (prelude.wires.length || prelude.operations.length) throw new Error('Place circuit operations inside a quantum block.')
}

export function quantumCircuitSource(candidate: ReturnType<typeof parseCandidate>, problem: Problem, name: string, instance: number) {
  requireTarget(candidate, problem)
  const kernel = candidate.kernels.get(name)
  if (!kernel || !problem.instances.includes(instance)) throw new Error('Select a declared quantum block and oracle instance.')
  compileKernel(candidate.definitions, kernel.body, kernel.param, problem)
  const binding = `oracle ${kernel.param} = [${representativeOracle(problem, instance).join(', ')}]`
  return `# ${candidate.name} / ${name}, representative oracle for ${problem.parameter} = ${instance}\n${binding}\n\n${candidate.definitions}${kernel.body.trimEnd()}\n`
}

function compileCandidate(source: string, problem: Problem) {
  const candidate = parseCandidate(source)
  requireTarget(candidate, problem)
  const kernels = new Map<string, ReturnType<typeof compileKernel>>()
  for (const [name, kernel] of candidate.kernels) {
    kernels.set(name, compileKernel(candidate.definitions, kernel.body, kernel.param, problem))
  }
  return { ...candidate, kernels }
}

function checkInstance(candidate: ReturnType<typeof compileCandidate>, problem: Problem, instance: number) {
  type Branch = { vars: Map<string, number>; weight: number; calls: number; answer?: number }
  const samples = new Map<string, number[]>()
  let invariant = true
  let visits = 0
  function run(body: Statement[], branches: Branch[]): Branch[] {
    for (const statement of body) {
      const next: Branch[] = []
      for (const branch of branches) {
        if (++visits > 100000) throw new Error('Candidate exceeds the limit of 100,000 classical branch steps per oracle instance.')
        if (branch.answer !== undefined) { next.push(branch); continue }
        const { expr } = statement
        if (statement.kind === 'sample') {
          if (expr.kind !== 'call' || expr.args.length !== 1 || expr.args[0].kind !== 'variable' || expr.args[0].name !== problem.oracle)
            throw new Error(`Expected sample QuantumFunction(${problem.oracle}).`)
          const kernel = candidate.kernels.get(expr.name)
          if (!kernel) throw new Error(`Unknown quantum function ${expr.name}.`)
          let probabilities = samples.get(expr.name)
          if (!probabilities) {
            probabilities = kernel.distribution(instance)
            samples.set(expr.name, probabilities)
          }
          invariant &&= kernel.invariant
          probabilities.forEach((probability, value) => {
            if (probability > 0) next.push({ vars: new Map(branch.vars).set(statement.name, value),
              calls: branch.calls + kernel.calls, weight: branch.weight * probability })
          })
          if (next.length > 100000) throw new Error('Candidate exceeds 100,000 measurement branches.')
        } else {
          const value = evaluate(expr, branch.vars, candidate.helpers)
          if (statement.kind === 'if' && value) {
            for (const child of run(statement.body, [branch])) next.push(child)
          } else {
            if (statement.kind === 'return') branch.answer = value
            if (statement.kind === 'assign') branch.vars.set(statement.name, value)
            next.push(branch)
          }
        }
      }
      branches = next
    }
    return branches
  }
  const outcomes = run(candidate.body, [{ vars: new Map(), weight: 1, calls: 0 }])
  let calls = 0
  let success = 0
  let overBudgetWeight = 0
  const accepted = new Map<number, boolean>()
  for (const branch of outcomes) {
    if (branch.answer === undefined) throw new Error('Every classical execution path must return an answer.')
    if (!accepted.has(branch.answer)) accepted.set(branch.answer, acceptsAnswer(problem, instance, branch.answer))
    if (accepted.get(branch.answer)) success += branch.weight
    if (branch.calls > problem.budget) overBudgetWeight += branch.weight
    calls = Math.max(calls, branch.calls)
  }
  // A theoretical zero can have a tiny positive floating-point residual after
  // interference. Avoid calling such a branch a proven budget violation.
  const uncertainBudget = calls > problem.budget && overBudgetWeight <= 1e-20
  const status = success + 1e-10 < problem.threshold || overBudgetWeight > 1e-20 ? 'Fail'
    : (problem.labelMode === 'exact' || invariant) && !uncertainBudget ? 'Pass' : 'Inconclusive'
  return { instance, success, calls, status, invariant, uncertainBudget, samples: Object.fromEntries(samples) }
}

export function checkCandidate(problem: Problem, source: string) {
  const candidate = compileCandidate(source, problem)
  const rows = problem.instances.map(value => checkInstance(candidate, problem, value))
  const status = rows.some(r => r.status === 'Fail') ? 'Fail' : rows.some(r => r.status === 'Inconclusive') ? 'Inconclusive' : 'Pass'
  return { name: candidate.name, status, rows }
}
