import type { ProblemSpec } from './problems.ts'
import { leanPredicate } from './proofPredicate.ts'
import type { Expr } from './specLanguage.ts'

type Value = { text: string; signed: boolean }
const nat = (text: string): Value => ({ text, signed: false })
const int = (v: Value) => v.signed ? v.text : `(Int.ofNat ${v.text})`
const asNat = (v: Value) => v.signed ? `(${v.text}).toNat` : v.text

// Translate the integer expressions of the problem, keeping natural-valued
// expressions in Nat and widening subtraction to Int before evaluating it.
function translate(e: Expr, vars: Map<string, Value>, spec: ProblemSpec): Value {
  const sub = (v: Expr) => translate(v, vars, spec)
  if (e.kind === 'constant') return nat(`(${e.value} : Nat)`)
  if (e.kind === 'variable') {
    const v = vars.get(e.name)
    if (!v) throw new Error(`Unknown Lean expression variable ${e.name}.`)
    return v
  }
  if (e.kind === 'call') {
    const args = e.args.map(sub)
    const helper = spec.helpers.get(e.name)
    if (helper) return translate(helper.expr, new Map(helper.params.map((p, i) => [p, args[i]])), spec)
    if (['min', 'max', 'gcd', 'lcm'].includes(e.name) && args.every(v => !v.signed))
      return nat(`(${['min', 'max'].includes(e.name) ? e.name : 'Nat.' + e.name} ${args[0].text} ${args[1].text})`)
    throw new Error(`Lean problem export does not yet support ${e.name} on these arguments.`)
  }
  if (e.kind !== 'binary') throw new Error('Use expression-form rules and helpers for Lean problem export.')
  const a = sub(e.left), b = sub(e.right)
  const signed = a.signed || b.signed || e.op === '-'
  const l = signed ? int(a) : a.text, r = signed ? int(b) : b.text
  const op = ({ '==': '=', '!=': '≠', '>=': '≥', '<=': '≤', '>': '>', '<': '<' } as Record<string, string>)[e.op]
  if (op) return nat(`(if ${l} ${op} ${r} then 1 else 0)`)
  if (e.op === 'and' || e.op === 'or') return nat(`(if ${l} ≠ 0 ${e.op === 'and' ? '∧' : '∨'} ${r} ≠ 0 then 1 else 0)`)
  if (['+', '-', '*'].includes(e.op)) return { signed, text: `(${l} ${e.op} ${r})` }
  if (e.op === '^' && !b.signed) return { signed: a.signed, text: `(${a.text} ^ ${b.text})` }
  if (e.op === 'mod' || e.op === 'div') {
    if (!signed) return nat(`(${l} ${e.op === 'mod' ? '%' : '/'} ${r})`)
    return { signed, text: `(${e.op === 'mod' ? 'Int.tmod' : 'Int.fdiv'} ${l} ${r})` }
  }
  throw new Error(`Unsupported operator in Lean problem expression: ${e.op}.`)
}

export function exportProblemLean(s: ProblemSpec): string {
  if (!s.claim) throw new Error('Add a prove statement after the query budget.')
  const ns = [...s.sizes.keys()]
  const vars = new Map(ns.map(n => [n, nat('p_' + n)]))
  const term = (e: Expr) => translate(e, vars, s)
  const hidden = 'p_' + s.parameter
  const sizes = ns.map(n => `(p_${n} : Nat)`).join(' ')
  const args = ns.map(n => 'p_' + n).join(' ')
  const width = (d: ProblemSpec['input']) => {
    if (d.kind === 'bits') return asNat(term(d.expr))
    if (d.expr.kind !== 'constant') throw new Error('Use UInt[width] for symbolic oracle domains in Lean claims.')
    return String(Math.ceil(Math.log2(d.expr.value + 1)))
  }
  const aw = width(s.input), lw = width(s.outputDomain)
  if (s.input.kind === 'inclusive' && s.input.expr.kind === 'constant' && 2 ** Number(aw) !== s.input.expr.value + 1)
    throw new Error('The Lean oracle input must cover a full bit-vector domain.')
  if (s.relationLast && (s.input.kind !== 'inclusive' || JSON.stringify(s.relationLast) !== JSON.stringify(s.input.expr)))
    throw new Error('Use domain(f) to quantify a symbolic oracle relation.')
  const ftype = `(BitVec ${aw} → BitVec ${lw})`
  const binders = `${sizes} (${hidden} : Nat)`
  const keyArgs = [args, hidden].filter(Boolean).join(' ')
  const out = ['import Std', '', 'set_option autoImplicit false', '', `namespace QProblem_${s.name}`, '']
  const budget = term(s.callBound)
  out.push(`def queryBudget ${sizes} : Nat := ${asNat(budget)}`,
    `def requiredSuccess : Nat × Nat := (${BigInt(s.numerator)}, ${BigInt(s.denominator)})`, '')
  vars.set(s.parameter, nat(hidden))
  if (s.accept) vars.set(s.accept.output, nat('answer'))
  const accepted = s.accept ? `${term(s.accept.expr).text} ≠ 0` : `answer = ${hidden}`
  if (s.accept) vars.delete(s.accept.output)
  out.push(`def accepts ${binders} (answer : Nat) : Prop := ${accepted}`, '')
  const rule = s.rule
  vars.set(rule.x, nat('x.toNat'))
  if (rule.kind === 'relation') vars.set(rule.y, nat('y.toNat'))
  const key = term(rule.expr)
  if (rule.kind === 'relation') out.push(`def promise ${binders} (f : ${ftype}) : Prop :=`,
    `  ∀ x y, f x = f y ↔ ${key.text} ≠ 0`)
  else {
    out.push(`def key ${binders} (x : BitVec ${aw}) : ${key.signed ? 'Int' : 'Nat'} := ${key.text}`, '',
      `def promise ${binders} (f : ${ftype}) : Prop :=`,
      s.labelMode === 'exact' ? `  ∀ x, ${key.signed ? 'Int.ofNat (f x).toNat' : '(f x).toNat'} = key ${keyArgs} x`
        : `  ∀ x y, f x = f y ↔ key ${keyArgs} x = key ${keyArgs} y`)
  }
  const admissible = ns.map(n => `0 < p_${n}`)
  if ('values' in s.hidden) admissible.push('(' + s.hidden.values.map(v => `${hidden} = ${v}`).join(' ∨ ') + ')')
  else {
    for (const [op, e] of [['≥', s.hidden.first], ['≤', s.hidden.last]] as const) {
      if (op === '≤' && e.kind === 'binary' && e.op === '-' && e.right.kind === 'constant' && e.right.value === 1 && !term(e.left).signed) {
        admissible.push(`${hidden} < ${term(e.left).text}`)
        continue
      }
      const v = term(e)
      admissible.push(`${v.signed ? int(nat(hidden)) : hidden} ${op} ${v.text}`)
    }
  }
  if (s.condition) admissible.push(`${term(s.condition).text} ≠ 0`)
  const dim = (w: number | string) => w === '$address' ? aw : w === '$label' ? lw : typeof w === 'number' ? String(w) : 'p_' + w
  out.push('', '-- Oracle property. The success threshold and query budget are candidate obligations.',
    `theorem claim ${binders} (f : ${ftype})`,
    ...admissible.map((h, i) => `    (h${i} : ${h})`),
    `    (hf : promise ${keyArgs} f)`)
  if (s.outputDomain.kind === 'inclusive') out.push(`    (_hrange : ∀ x, (f x).toNat ≤ ${term(s.outputDomain.expr).text})`)
  if (s.assumption) out.push(`    (hwhen : ${leanPredicate(s.assumption.formula, () => 'f', '', dim)})`)
  const simp = rule.kind === 'relation' ? 'promise' : 'promise, key'
  out.push(`    : ${leanPredicate(s.claim.formula, () => 'f', '', dim)} := by`,
    `  simp only [${simp}] at hf`, '  try simp at *',
    '  all_goals first',
    '  | solve | simp (disch := first | omega | apply Nat.dvd_of_mod_eq_zero; assumption) [hf, BitVec.toNat_ofNat, Nat.pow_succ, Nat.mod_mod_of_dvd, Nat.add_mod_left, Nat.mod_eq_of_lt, if_pos, if_neg, *]',
    '  | solve | omega',
    '', `end QProblem_${s.name}`, '')
  return out.join('\n')
}
