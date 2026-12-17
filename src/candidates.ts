import { evaluateState, maxStateQubits, parseMachineBlock, parseQSpec } from './qspec.ts'
import type { Operation, Program } from './qspec.ts'
import { applyLocal, applyOracle, multiply, one, toMatrix, zero } from './shadow.ts'
import type { Complex } from './shadow.ts'

import { Reader, expression, evaluate, builtins } from './specLanguage.ts'
import type { Expr, Helper } from './specLanguage.ts'
import { acceptsAnswer, representativeOracle } from './problems.ts'
import type { Problem } from './problems.ts'
import type { CandidateBlock } from './candidateBlock.ts'
import { concrete, eliminationSpace, expressionCost, liveBits } from './resourceCost.ts'

type Statement = { kind: 'assign'; name: string; expr: Expr } | { kind: 'sample'; name: string; kernel: string }
  | { kind: 'batch'; name: string; kernel: string; count: Expr }
  | { kind: 'kernelVector'; name: string; matrix: string }
  | { kind: 'return'; expr: Expr } | { kind: 'if'; expr: Expr; body: Statement[] }
function statements(p: Reader, oracle: { name?: string }, helpers: Map<string, Helper>): Statement[] {
  p.need('{')
  const result: Statement[] = []
  while (!p.eat('}')) {
    if (p.eat('if')) result.push({ kind: 'if', expr: expression(p), body: statements(p, oracle, helpers) })
    else if (p.eat('return')) result.push({ kind: 'return', expr: expression(p) })
    else {
      const name = p.name()
      p.need('=')
      const kind = p.eat('sample') ? 'sample' : p.eat('samples') ? 'batch' : 'assign'
      const expr = expression(p)
      if (kind !== 'assign') {
        if (expr.kind !== 'call' || expr.args.length !== 1 || expr.args[0].kind !== 'variable')
          p.fail('Pass the candidate oracle to the sampled quantum block.')
        const argument = expr.args[0].name
        // Older files leave the single oracle parameter implicit.
        oracle.name ??= argument
        if (argument !== oracle.name) p.fail(`Expected the candidate oracle ${oracle.name}, found ${argument}.`)
        if (kind === 'batch') {
          p.need('count')
          const count = expression(p)
          result.push({ kind, name, kernel: expr.name, count: batchCount(count, argument) })
        } else result.push({ kind, name, kernel: expr.name })
      } else if (expr.kind === 'call' && expr.name === 'kernelVector' && !helpers.has(expr.name)) {
        const matrix = expr.args[0]
        if (expr.args.length !== 1 || matrix?.kind !== 'variable') p.fail('kernelVector expects a sample matrix.')
        result.push({ kind: 'kernelVector', name, matrix: matrix.name })
      } else result.push({ kind, name, expr })
    }
  }
  return result
}

// Counts are public functions of the selected oracle's dimensions.
function batchCount(e: Expr, oracle: string): Expr {
  if (e.kind === 'constant') return e
  if (e.kind === 'binary' && ['+', '*'].includes(e.op))
    return { ...e, left: batchCount(e.left, oracle), right: batchCount(e.right, oracle) }
  if (e.kind === 'call' && ['inputWidth', 'outputWidth'].includes(e.name) && e.args.length === 1 &&
      e.args[0].kind === 'variable' && e.args[0].name === oracle) return { kind: 'variable', name: e.name }
  throw new Error('Sample counts support constants, oracle widths, addition and multiplication.')
}

// Eliminate one low column at a time. Save the pivot tails for back substitution.
export function eliminate(width: number, rows: readonly number[]) {
  let equations = rows.map(BigInt)
  const pivots: bigint[] = []
  let answer = 0n, steps = 0
  for (let col = 0; col < width; col++) {
    steps += 8 * (rows.length + 1) * (width - col + 1)
    const pivot = equations.find(r => (r & 1n) !== 0n)
    if (pivot === undefined) { answer = 1n; break }
    const tail = pivot >> 1n
    pivots.push(tail)
    equations = equations.map(r => (r >> 1n) ^ ((r & 1n) ? tail : 0n))
  }
  if (pivots.length === width) steps++
  for (const pivot of pivots.reverse()) {
    let intersection = pivot & answer, parity = 0n
    while (intersection) { parity ^= 1n; intersection &= intersection - 1n }
    answer = 2n * answer + parity
  }
  return { answer: Number(answer), steps }
}

function sampleHistories(probabilities: readonly number[], count: number, remaining: number) {
  if (!Number.isSafeInteger(count) || count > 100000) throw new Error('Too many sample rounds for preview.')
  const support = probabilities.flatMap((p, y) => p > 0 ? [{ p, y }] : [])
  if (support.length ** count > remaining) throw new Error('The sample matrix exceeds the preview branch limit. Use Lean for arbitrary widths.')
  if (support.length === 1) return [{ rows: Array<number>(count).fill(support[0].y), weight: support[0].p ** count }]
  let histories: { rows: number[]; weight: number }[] = [{ rows: [], weight: 1 }]
  for (let i = 0; i < count; i++) histories = histories.flatMap(h =>
    support.map(({p, y}) => ({rows: [...h.rows, y], weight: h.weight * p})))
  return histories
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

function compileKernel(program: Program, oracle: string, problem: Problem) {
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
      if (2 ** target.length < problem.labels)
        throw new Error(`${problem.name} requires space for ${problem.labels} oracle labels. The ${target.length}-qubit target holds ${2 ** target.length}.`)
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
  return { calls, invariant, qubits: n, readWidth: width,
    gateCount: program.operations.filter(op => op.unitary || op.query).length,
    distribution(instance: number) {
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
  while (p.word && !(p.word === 'candidate' || (['circuit', 'quantum', 'classical'].includes(p.word) &&
    p.tokens[p.pos + 2]?.[0] === '('))) p.pos++
  const definitions = source.slice(0, p.offset)
  const kernels = new Map<string, { param: string; body: string; declaration: string; start: number; end: number; block?: CandidateBlock; proofIssue?: string }>()
  const helpers = new Map<string, Helper>()
  while (['circuit', 'quantum', 'classical'].includes(p.word)) {
    const start = p.offset
    const quantum = p.eat('circuit') || p.eat('quantum')
    if (!quantum) p.need('classical')
    const name = p.name()
    if (kernels.has(name) || helpers.has(name) || builtins.has(name)) p.fail(`Duplicate function ${name}.`)
    p.need('(')
    const param = p.name()
    if (quantum) {
      p.need(')')
      const body = p.blockSource()
      const end = p.tokens[p.pos - 1].index + 1
      const declaration = source.slice(start, end)
      const kernel = { param, body, declaration, start, end }
      try { kernels.set(name, { ...kernel, block: parseMachineBlock(declaration) }) }
      catch (error) {
        // General QSpec blocks continue to use the existing numerical compiler.
        kernels.set(name, { ...kernel, proofIssue: error instanceof Error ? error.message : String(error) })
      }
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
  const oracle: { name?: string } = {}
  if (p.eat('(')) { oracle.name = p.name(); p.need(')') }
  const target = p.eat('for') ? p.name() : undefined // Legacy annotation.
  const body = statements(p, oracle, helpers)
  if (p.word) p.fail('Unexpected text after the candidate.')
  const prelude = parseQSpec(definitions)
  if (prelude.wires.length || prelude.operations.length) throw new Error('Place circuit operations inside a quantum block.')
  return { name, target, definitions, bindings: prelude.bindings, kernels, helpers, body }
}

export function circuitPreview(candidate: ReturnType<typeof parseCandidate>, problem: Problem, instance: number) {
  return { bindings: candidate.bindings, table: representativeOracle(problem, instance),
    outputWidth: Math.max(1, Math.ceil(Math.log2(problem.labels))) }
}

export function quantumCircuitSource(candidate: ReturnType<typeof parseCandidate>, problem: Problem, name: string, instance: number) {
  const kernel = candidate.kernels.get(name)
  if (!kernel || !problem.instances.includes(instance)) throw new Error('Select a declared quantum block and oracle instance.')
  const preview = circuitPreview(candidate, problem, instance)
  const program = parseQSpec(kernel.declaration, undefined, undefined, preview)
  const body = program.concreteBody!
  const binding = `oracle ${kernel.param} = [${preview.table.join(', ')}]`
  return `# ${candidate.name} / ${name}, representative oracle for ${problem.parameter} = ${instance}\n${binding}\n\n${candidate.definitions}\n${body.trimEnd()}\n`
}

function compileCandidate(source: string, problem: Problem) {
  const candidate = parseCandidate(source)
  if (Object.keys(problem.resourceLimits).length && (candidate.helpers.size || new Reader(candidate.definitions).word || [...candidate.kernels.values()].some(k => !k.block)))
    throw new Error('Time/space accounting requires supported primitive blocks and inline classical expressions.')
  const kernels = new Map<string, ReturnType<typeof compileKernel>>()
  const preview = circuitPreview(candidate, problem, problem.instances[0])
  for (const [name, kernel] of candidate.kernels) {
    const program = parseQSpec(kernel.declaration, undefined, undefined, preview)
    kernels.set(name, compileKernel(program, kernel.param, problem))
  }
  const dimensions = new Map([['inputWidth', Math.log2(preview.table.length)], ['outputWidth', preview.outputWidth]])
  return { ...candidate, kernels, dimensions }
}

function checkInstance(candidate: ReturnType<typeof compileCandidate>, problem: Problem, instance: number) {
  const metered = Object.keys(problem.resourceLimits).length > 0
  type Branch = { vars: Map<string, number>; weight: number; calls: number; answer?: number
    matrices: Map<string, { width: number; rows: number[] }>
    widths: Map<string, number>; time: number; space: number }
  const samples = new Map<string, number[]>()
  let invariant = true
  let visits = 0
  function run(body: Statement[], branches: Branch[]): Branch[] {
    for (const statement of body) {
      const next: Branch[] = []
      for (const branch of branches) {
        if (++visits > 100000) throw new Error('Candidate exceeds the limit of 100,000 classical branch steps per oracle instance.')
        if (branch.answer !== undefined) { next.push(branch); continue }
        const live = metered ? liveBits(branch.widths, concrete) : 0
        if (statement.kind === 'sample' || statement.kind === 'batch') {
          const kernel = candidate.kernels.get(statement.kernel)
          if (!kernel) throw new Error(`Unknown quantum function ${statement.kernel}.`)
          let probabilities = samples.get(statement.kernel)
          if (!probabilities) {
            probabilities = kernel.distribution(instance)
            samples.set(statement.kernel, probabilities)
          }
          invariant &&= kernel.invariant
          if (statement.kind === 'batch') {
            const count = evaluate(statement.count, candidate.dimensions, new Map())
            const histories = sampleHistories(probabilities, count, 100000 - next.length)
            const bits = kernel.readWidth * count
            const widths = new Map(branch.widths).set(statement.name, bits)
            const vars = new Map(branch.vars)
            vars.delete(statement.name)
            for (const h of histories) next.push({ ...branch, vars: new Map(vars), widths, weight: branch.weight * h.weight,
              matrices: new Map(branch.matrices).set(statement.name, { width: kernel.readWidth, rows: h.rows }),
              time: branch.time + 1 + count * (kernel.qubits + kernel.gateCount + kernel.readWidth + 1),
              space: Math.max(branch.space, live + bits + (count ? kernel.qubits + kernel.readWidth : 0)),
              calls: branch.calls + count * kernel.calls })
            continue
          }
          const matrices = new Map(branch.matrices)
          matrices.delete(statement.name)
          const widths = metered ? new Map(branch.widths).set(statement.name, kernel.readWidth) : branch.widths
          probabilities.forEach((probability, value) => {
            if (probability > 0) next.push({ vars: new Map(branch.vars).set(statement.name, value),
              matrices, widths, time: branch.time + kernel.qubits + kernel.gateCount + kernel.readWidth + 1,
              space: Math.max(branch.space, live + kernel.qubits + kernel.readWidth),
              calls: branch.calls + kernel.calls, weight: branch.weight * probability })
          })
          if (next.length > 100000) throw new Error('Candidate exceeds 100,000 measurement branches.')
        } else if (statement.kind === 'kernelVector') {
          const matrix = branch.matrices.get(statement.matrix)
          if (!matrix) throw new Error('kernelVector expects a sample matrix.')
          const result = eliminate(matrix.width, matrix.rows)
          branch.time += result.steps
          branch.space = Math.max(branch.space, live + eliminationSpace(matrix.width, matrix.rows.length, concrete))
          branch.vars.set(statement.name, result.answer)
          branch.widths = new Map(branch.widths).set(statement.name, matrix.width)
          branch.matrices = new Map(branch.matrices)
          branch.matrices.delete(statement.name)
          next.push(branch)
        } else {
          if (metered) {
            const cost = expressionCost(statement.expr, branch.widths, concrete)
            branch.time += cost.time + 1
            branch.space = Math.max(branch.space, live + cost.space)
            if (!Number.isSafeInteger(branch.time) || !Number.isSafeInteger(branch.space)) throw new Error('Preview resource count exceeds the integer limit.')
            if (statement.kind === 'assign') branch.widths = new Map(branch.widths).set(statement.name, cost.width)
          }
          const value = evaluate(statement.expr, branch.vars, candidate.helpers)
          if (statement.kind === 'if' && value) {
            for (const child of run(statement.body, [branch])) next.push(child)
          } else {
            if (statement.kind === 'return') branch.answer = value
            if (statement.kind === 'assign') {
              branch.vars.set(statement.name, value)
              branch.matrices = new Map(branch.matrices)
              branch.matrices.delete(statement.name)
            }
            next.push(branch)
          }
        }
      }
      branches = next
    }
    return branches
  }
  const outcomes = run(candidate.body, [{ vars: new Map(), matrices: new Map(), weight: 1, calls: 0, widths: new Map(), time: 0, space: 0 }])
  let calls = 0
  let time = 0, space = 0
  let success = 0
  let overBudget = false
  let overBudgetWeight = 0
  const accepted = new Map<number, boolean>()
  for (const branch of outcomes) {
    if (branch.answer === undefined) throw new Error('Every classical execution path must return an answer.')
    if (!accepted.has(branch.answer)) accepted.set(branch.answer, acceptsAnswer(problem, instance, branch.answer))
    if (accepted.get(branch.answer)) success += branch.weight
    const limits = problem.resourceLimits
    if ((problem.budget !== undefined && branch.calls > problem.budget) || (limits.time?.value !== undefined && branch.time > limits.time.value)
      || (limits.space?.value !== undefined && branch.space > limits.space.value)) {
      overBudget = true
      overBudgetWeight += branch.weight
    }
    calls = Math.max(calls, branch.calls)
    time = Math.max(time, branch.time)
    space = Math.max(space, branch.space)
  }
  // A theoretical zero can have a tiny positive floating-point residual after
  // interference. Avoid calling such a branch a proven budget violation.
  const uncertainBudget = overBudget && overBudgetWeight <= 1e-20
  const status = success + 1e-10 < problem.threshold || overBudgetWeight > 1e-20 ? 'Fail'
    : (problem.labelMode === 'exact' || invariant) && !uncertainBudget &&
      !Object.values(problem.resourceLimits).some(limit => limit.asymptotic) ? 'Pass' : 'Inconclusive'
  return { instance, success, calls, time: metered ? time : undefined, space: metered ? space : undefined,
    status, invariant, uncertainBudget, samples: Object.fromEntries(samples) }
}

export function checkCandidate(problem: Problem, source: string) {
  const candidate = compileCandidate(source, problem)
  const rows = problem.instances.map(value => checkInstance(candidate, problem, value))
  const status = rows.some(r => r.status === 'Fail') ? 'Fail' : rows.some(r => r.status === 'Inconclusive') ? 'Inconclusive' : 'Pass'
  return { name: candidate.name, status, rows }
}
