import type { ProofCircuit } from './proofCircuit.ts'
import { leanPredicate } from './proofPredicate.ts'

// H and uniform preparation contribute one common, positive normalization
// factor per operation. Integer amplitude numerators suffice for zero claims.
export function exportLean(c: ProofCircuit): string {
  const dim = (v: number | string) => typeof v === 'number' ? String(v) : 'p_' + v
  const field = (name: string) => 'r_' + name
  const width = (id: string) => dim(c.registers.find(reg => reg.name === id)!.width)
  const widths = c.parameters.filter(p => c.registers.some(r => r.width === p.name))
  const natural = (p: { name: string }) => `(${dim(p.name)} : Nat)`
  const basis = ['Basis', ...widths.map(p => dim(p.name))].join(' ')
  const inputs = c.oracles.filter(f => f.kind === 'input')
  const oracleTerm = (f: ProofCircuit['oracles'][number]) => f.kind === 'table' && typeof c.registers.find(r => r.name === f.target)!.width === 'string'
    ? `(f_${f.name} ${width(f.target)})` : 'f_' + f.name
  const params = [
    ...c.parameters.map(natural),
    ...inputs.map(f => `(f_${f.name} : BitVec ${width(f.address)} → BitVec ${width(f.target)})`),
  ]
  const args = [...c.parameters.map(p => dim(p.name)), ...inputs.map(f => 'f_' + f.name)]
  const out = [
    'import Std', '', 'set_option autoImplicit false', '',
    `namespace QSpec_${c.name}`, '',
    `structure Basis ${widths.map(natural).join(' ')} where`,
    ...c.registers.map(r => `  ${field(r.name)} : BitVec ${dim(r.width)}`), '',
  ]
  for (const f of c.oracles) {
    if (f.kind !== 'table') continue
    const w = c.registers.find(r => r.name === f.target)!.width
    const binder = typeof w === 'string' ? ` (${dim(w)} : Nat)` : ''
    out.push(`def f_${f.name}${binder} (x : BitVec ${width(f.address)}) : BitVec ${dim(w)} :=`,
      '  match x.toNat with', ...f.values.map((y, x) => `  | ${x} => ${y}`), '  | _ => 0', '')
  }
  out.push(
    '-- Exact real amplitude numerators. Uniform preparations and Hadamards omit',
    '-- a common positive factor, so a zero numerator is exactly a zero amplitude.',
    `def amplitude ${params.join(' ')} : ${basis} → Int :=`,
  )
  const zeros = c.registers.filter(r => r.initial === 'zero').map(r => `b.${field(r.name)} = 0`)
  out.push(`  let a0 : ${basis} → Int := fun ${zeros.length ? 'b' : '_'} => ${zeros.length ? 'if ' + zeros.join(' ∧ ') + ' then 1 else 0' : '1'}`)
  c.steps.forEach((op, i) => {
    const prev = 'a' + i
    function at(name: string, v: string) { return `${prev} { b with ${field(name)} := ${v} }` }
    let body: string
    if (op.kind === 'query') {
      const f = op.oracle
      body = at(f.target, `b.${field(f.target)} ^^^ (${oracleTerm(f)} b.${field(f.address)})`)
    } else if (op.kind === 'shift') {
      // Pull back by the inverse permutation to compute each output amplitude.
      const shifted = at(op.target, `b.${field(op.target)} - BitVec.ofNat ${width(op.target)} ${dim(op.by)}`)
      body = `if b.${field(op.control)} = 1 then ${shifted} else ${prev} b`
    } else if (op.kind === 'X') {
      body = at(op.target, `b.${field(op.target)} ^^^ 1`)
    } else {
      const low = at(op.target, '0'), high = at(op.target, '1')
      body = `if b.${field(op.target)} = 0 then ${low} + ${high} else ${low} - ${high}`
    }
    out.push(`  let a${i + 1} : ${basis} → Int := fun b => ${body}`)
  })
  const measured = 'b.' + field(c.measurement.target)
  const oracleName = (name: string) => oracleTerm(c.oracles.find(f => f.name === name)!)
  out.push(`  a${c.steps.length}`, '', '-- Every basis state violating the claimed readout condition has zero amplitude.',
    `theorem claim_${c.measurement.bit} ${params.join(' ')}`)
  for (const p of c.parameters.filter(p => p.kind === 'size')) out.push(`    (_positive_${p.name} : 0 < ${dim(p.name)})`)
  if (c.assumption) out.push(`    (hwhen : ${leanPredicate(c.assumption.formula, oracleName, measured)})`)
  out.push(`    (b : ${basis}) (hout : ¬ ${leanPredicate(c.claim.formula, oracleName, measured)}) :`,
    `    amplitude ${[...args, 'b'].join(' ')} = 0 := by`)
  const simplify = `rcases (show ∀ v : BitVec 1, v = 0 ∨ v = 1 by decide) ${measured} with hb | hb <;> simp_all [amplitude]`
  const smallFixed = !args.length && c.registers.reduce((n, r) => n + Number(r.width), 0) <= 8
  if (smallFixed) {
    const fields = c.registers.map((_, i) => 'v' + i).join(' ')
    out.push('  first', `  | solve | ${simplify}`, '  | cases b with', `    | mk ${fields} =>`,
      `      revert ${fields}`, '      decide')
  } else out.push(`  ${simplify}`)
  out.push('', `end QSpec_${c.name}`, '')
  return out.join('\n')
}
