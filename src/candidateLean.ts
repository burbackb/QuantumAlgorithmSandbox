import { parseCandidate } from './candidates.ts'
import type { CandidateBlock, Width } from './candidateBlock.ts'
import { candidateNatExpression as natural, problemLeanContract } from './problemLean.ts'
import type { ProblemSpec } from './problems.ts'
import { Reader } from './specLanguage.ts'
import { eliminationSpace, expressionCost, liveBits, symbolic } from './resourceCost.ts'

type Candidate = ReturnType<typeof parseCandidate>
type Bindings = Map<string, string>

export function exportCandidateLean(s: ProblemSpec, candidate: Candidate, machine: string, proof?: string, resourceOnly = false) {
  if (new Reader(candidate.definitions).word || candidate.helpers.size)
    throw new Error('Paired Lean proofs currently support primitive quantum blocks and inline classical expressions.')
  const { out, aw, lw, ftype, sizes, args, binders, keyArgs, hypotheses, bounds } = problemLeanContract(s, true)
  const width = (w: Width) => typeof w === 'number' ? String(w) : w === 'inputWidth' ? aw : `(max 1 ${lw})`
  const compatible = new Set(bounds)
  const metered = Object.keys(s.resources).length > 0
  if (resourceOnly && !metered) throw new Error('Declare a time or space bound in the problem.')
  const sampleCosts = new Map<string, { qubits: string; read: string; gates: string }>()
  function emitBlock(name: string, block: CandidateBlock) {
    const dims = block.registers.map(r => width(r.width))
    dims.forEach(w => compatible.add(`0 < ${w}`))
    const gates = block.steps.map(op => {
      if (op.kind === 'query') {
        compatible.add(`${dims[op.address]} = ${aw}`)
        compatible.add(`${lw} ≤ ${dims[op.target]}`)
        return `[Gate.query ${op.address} ${op.target}]`
      }
      const gate = `Gate.${op.kind.toLowerCase()} ${op.reg}`
      if (op.index !== undefined) {
        const width = block.registers[op.reg].width
        if (typeof width === 'number') return `[${gate} ${width - 1 - op.index}]`
        compatible.add(`${op.index} < ${dims[op.reg]}`)
        return `[${gate} (${dims[op.reg]} - 1 - ${op.index})]`
      }
      return op.each ? `((List.range ${dims[op.reg]}).map (${gate}))` : `[${gate} 0]`
    })
    const initial = block.registers.map(r => BigInt('0b' + r.bits).toString()).join(', ')
    let code = gates.join(' ++ ') || '[]'
    if (metered) {
      out.push(`def gates_${name} ${sizes} : List Gate := ${code}`)
      code = `gates_${name} ${args}`.trimEnd()
      sampleCosts.set(name, { qubits: '(' + dims.join(' + ') + ')', read: dims[block.readout], gates: `(${code}).length` })
    }
    return `block (fun x => (f (BitVec.ofNat ${aw} x)).toNat) [${initial}] (${code}) ${block.readout}`
  }
  out.push('', `namespace Candidate_${candidate.name}`, 'open CandidateMachine', '')
  for (const [name, kernel] of candidate.kernels) {
    if (!kernel.block) throw new Error(`${name} cannot be translated to the Lean machine. ${kernel.proofIssue}`)
    const body = emitBlock(name, kernel.block)
    out.push(`def block_${name} ${sizes} (f : ${ftype}) : Run :=`, '  ' + body, '')
  }
  let count = 0
  type Matrix = { term: string; width: string; rows: string }
  function program(body: Candidate['body'], vars: Bindings, indent: string, widths: Bindings, matrices = new Map<string, Matrix>()): string {
    if (++count > 10000) throw new Error('Candidate exceeds the paired proof expansion limit.')
    const [first, ...rest] = body
    if (!first) throw new Error('Each candidate execution path must return an answer.')
    const live = metered ? liveBits(widths, symbolic) : ''
    const expr = 'expr' in first && metered ? expressionCost(first.expr, widths, symbolic) : undefined
    const charge = expr ? `(${expr.time} + 1) (${live} + ${expr.space})` : ''
    if (first.kind === 'return') {
      const answer = natural(first.expr, vars)
      return indent + (metered ? `finish ${answer} ${charge}` : `pureAnswer ${answer}`)
    }
    const lead = expr ? indent + 'spend ' + charge + ' <|\n' : ''
    if (expr) indent += '  '
    if (first.kind === 'if') return lead + indent + 'if ' + natural(first.expr, vars) + ' ≠ 0 then\n' +
      program([...first.body, ...rest], vars, indent + '  ', widths, matrices) + '\n' + indent + 'else\n' + program(rest, vars, indent + '  ', widths, matrices)
    const name = 'v_' + count
    const next = new Map(vars).set(first.name, name)
    const remaining = new Map(matrices)
    remaining.delete(first.name)
    if (first.kind === 'kernelVector') {
      const m = matrices.get(first.matrix)
      if (!m) throw new Error('kernelVector expects a sample matrix.')
      const result = `result_${count}`
      const space = eliminationSpace(m.width, m.rows, symbolic)
      const charge = metered ? `spend ${result}.2 (${live} + ${space}) <|\n${indent}` : ''
      return indent + `let ${result} := CandidateMachine.eliminate ${m.width} ${m.term}\n` +
        indent + charge + `let ${name} := ${result}.1\n` +
        program(rest, next, indent, new Map(widths).set(first.name, m.width), remaining)
    }
    if (first.kind === 'assign') return lead + indent + `let ${name} := ${natural(first.expr, vars)}\n` +
      program(rest, next, indent, expr ? new Map(widths).set(first.name, expr.width) : widths, remaining)
    if (!candidate.kernels.has(first.kernel)) throw new Error(`Unknown quantum block ${first.kernel}.`)
    const block = `(block_${first.kernel} ${args} f)`
    const c = sampleCosts.get(first.kernel)
    if (first.kind === 'batch') {
      const kernel = candidate.kernels.get(first.kernel)!.block!
      const read = width(kernel.registers[kernel.readout].width)
      const rows = natural(first.count, new Map([['inputWidth', aw], ['outputWidth', `(max 1 ${lw})`]]))
      const bits = `(${read} * ${rows})`
      const step = c ? `sampled ${block} 0 0` : `CandidateMachine.bind ${block}`
      const charge = c ? `spend (1 + ${rows} * (${c.qubits} + ${c.gates} + ${read} + 1)) (${live} + ${bits} + (if ${rows} = 0 then 0 else ${c.qubits} + ${read})) <|\n${indent}` : ''
      remaining.set(first.name, {term: name, width: read, rows})
      next.delete(first.name)
      return indent + charge + `draws (${step}) ${rows} fun ${name} =>\n` +
        program(rest, next, indent + '  ', new Map(widths).set(first.name, bits), remaining)
    }
    const call = c ? `sampled ${block} (${c.qubits} + ${c.gates} + ${c.read} + 1) (${live} + ${c.qubits} + ${c.read})` : `CandidateMachine.bind ${block}`
    return indent + `${call} fun ${name} =>\n` + program(rest, next, indent + '  ', c ? new Map(widths).set(first.name, c.read) : widths, remaining)
  }
  out.push(`def ${metered ? 'execution' : 'run'} ${sizes} (f : ${ftype}) : ${metered ? 'List Metered' : 'Run'} :=`,
    program(candidate.body, new Map(), '  ', new Map()), '')
  if (metered) {
    out.push(`def run ${sizes} (f : ${ftype}) := (execution ${args} f).map Metered.outcome`, '')
    const bigO = Object.values(s.resources).some(b => b.asymptotic)
    const inputSize = [...s.sizes.keys()].map(n => 'p_' + n).join(' + ')
    const limits = Object.entries(s.resources).map(([name, b]) => b.asymptotic
      ? `(cutoff ≤ ${inputSize} → ${name} ≤ factor * (${name}Bound ${args}))`
      : `(${name} ≤ ${name}Bound ${args})`)
    out.push('def ResourceBounds : Prop :=', bigO ? '  ∃ factor cutoff : Nat, 0 < factor ∧' : '',
      `  ∀ ${binders} (f : ${ftype})`, ...hypotheses,
      `    , ${[...compatible].map(c => '(' + c + ') ∧ ').join('')}AllCosts (execution ${args} f) fun time space =>`,
      '      ' + limits.join(' ∧ '), '')
  }
  out.push(
    `instance ${binders} (answer : Nat) : Decidable (accepts ${keyArgs} answer) := by unfold accepts; infer_instance`, '',
    `def ${metered ? 'Correct' : 'Solves'} : Prop := ∀ ${binders} (f : ${ftype})`, ...hypotheses,
    `    , ${[...compatible].map(c => '(' + c + ') ∧ ').join('')}meets (run ${args} f)`,
    `        (fun answer => decide (accepts ${keyArgs} answer)) requiredSuccess ${s.callBound ? '(some (queryBudget ' + args + '))' : 'none'}`, '',
    ...(metered ? ['def Solves : Prop := Correct ∧ ResourceBounds', ''] : []),
    proof ?? (resourceOnly ? `theorem resources_verified : ResourceBounds := by\n  unfold ResourceBounds\n  first | decide | simp_all [AllCosts, execution, sampled, spend, finish, ${Object.keys(s.resources).map(name => name + 'Bound').join(', ')}]` :
      `theorem verified : Solves := by\n  unfold Solves\n  intros\n  first | solve | decide | solve | simp_all [run, meets, mass, pureAnswer, accepts, requiredSuccess${s.callBound ? ', queryBudget' : ''}]`),
    '', resourceOnly ? 'theorem checkedResources : ResourceBounds := resources_verified' : 'theorem checked : Solves := verified',
    '', `end Candidate_${candidate.name}`, `end QProblem_${s.name}`, '',
    `#print axioms QProblem_${s.name}.Candidate_${candidate.name}.${resourceOnly ? 'checkedResources' : 'checked'}`, '')
  return machine.trimEnd() + '\n\n' + out.slice(1).join('\n')
}
