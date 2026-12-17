import type { ProblemSpec } from './problems.ts'
import { leanPredicate } from './proofPredicate.ts'
import type { Expr, Helper } from './specLanguage.ts'
import { builtins } from './specLanguage.ts'

type Value = { text: string; signed: boolean; positive?: boolean }
const nat = (text: string, positive = false): Value => ({ text, signed: false, positive })
const int = (v: Value) => v.signed ? v.text : `(Int.ofNat ${v.text})`
const asNat = (v: Value) => v.signed ? `(${v.text}).toNat` : v.text

// Translate the integer expressions of the problem, keeping natural-valued
// expressions in Nat and widening subtraction to Int before evaluating it.
function translate(e: Expr, vars: Map<string, Value>, helpers: Map<string, Helper>, total: boolean): Value {
  const sub = (v: Expr) => translate(v, vars, helpers, total)
  if (e.kind === 'constant') return nat(`(${e.value} : Nat)`, e.value > 0)
  if (e.kind === 'variable') {
    const v = vars.get(e.name)
    if (!v) throw new Error(`Unknown Lean expression variable ${e.name}.`)
    return v
  }
  if (e.kind === 'call') {
    const args = e.args.map(sub)
    const helper = helpers.get(e.name)
    if (helper) return translate(helper.expr, new Map(helper.params.map((p, i) => [p, args[i]])), helpers, total)
    if (builtins.get(e.name) !== args.length) throw new Error(`Unknown classical function or incorrect arity: ${e.name}.`)
    if (e.name === 'bitLength' && !args[0].signed)
      return nat(`(let v := ${args[0].text}; if v = 0 then 0 else Nat.log2 v + 1)`)
    if (e.name === 'bit' && args.every(v => !v.signed))
      return nat(`(if ${args[0].text}.testBit ${args[1].text} then 1 else 0)`)
    if (e.name === 'xor' && args.every(v => !v.signed)) return nat(`(${args[0].text} ^^^ ${args[1].text})`)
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
  if (['+', '-', '*'].includes(e.op)) return { signed, text: `(${l} ${e.op} ${r})`,
    positive: !signed && (e.op === '+' ? a.positive || b.positive : a.positive && b.positive) }
  if (e.op === '^' && !b.signed) return { signed: a.signed, positive: a.positive, text: `(${a.text} ^ ${b.text})` }
  if (e.op === 'mod' || e.op === 'div') {
    if (total && !b.positive) throw new Error('Paired Lean proofs require a provably positive divisor.')
    if (!signed) return nat(`(${l} ${e.op === 'mod' ? '%' : '/'} ${r})`)
    return { signed, text: `(${e.op === 'mod' ? 'Int.tmod' : 'Int.fdiv'} ${l} ${r})` }
  }
  throw new Error(`Unsupported operator in Lean problem expression: ${e.op}.`)
}

export function candidateNatExpression(e: Expr, vars: Map<string, string>) {
  const value = translate(e, new Map([...vars].map(([k, v]) => [k, nat(v)])), new Map(), true)
  if (value.signed) throw new Error('Paired Lean proofs currently require natural-valued candidate expressions.')
  return value.text
}

export function problemLeanContract(s: ProblemSpec, paired = false) {
  const ns = [...s.sizes.keys()]
  const vars = new Map(ns.map(n => [n, nat('p_' + n, true)]))
  const term = (e: Expr) => translate(e, vars, s.helpers, paired)
  const bounds: string[] = []
  const naturalBound = (e: Expr) => {
    const v = term(e)
    if (v.signed) bounds.push(`0 ≤ ${v.text}`)
    return asNat(v)
  }
  const hidden = 'p_' + s.parameter
  const sizes = ns.map(n => `(p_${n} : Nat)`).join(' ')
  const args = ns.map(n => 'p_' + n).join(' ')
  const width = (d: ProblemSpec['input']) => {
    if (d.kind === 'bits') return naturalBound(d.expr)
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
  if (s.callBound) out.push(`def queryBudget ${sizes} : Nat := ${naturalBound(s.callBound)}`)
  out.push(`def requiredSuccess : Nat × Nat := (${BigInt(s.numerator)}, ${BigInt(s.denominator)})`, '')
  for (const [name, limit] of Object.entries(s.resources))
    out.push(`def ${name}Bound ${sizes} : Nat := ${naturalBound(limit.expr)}`, '')
  const positive = 'values' in s.hidden ? s.hidden.values.every(v => v > 0) : term(s.hidden.first).positive
  vars.set(s.parameter, nat(hidden, positive))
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
  const hypotheses = [...admissible.map((h, i) => `    (h${i} : ${h})`), `    (hf : promise ${keyArgs} f)`]
  if (s.outputDomain.kind === 'inclusive') hypotheses.push(`    (_hrange : ∀ x, (f x).toNat ≤ ${term(s.outputDomain.expr).text})`)
  return { out, hypotheses, bounds, aw, lw, ftype, sizes, args, binders, keyArgs }
}

export function resourceLimitsLean(s: ProblemSpec, args: string) {
  const bigO = Object.values(s.resources).some(b => b.asymptotic)
  const inputSize = [...s.sizes.keys()].map(n => 'p_' + n).join(' + ')
  const limits = Object.entries(s.resources).map(([name, b]) => b.asymptotic
    ? `(cutoff ≤ ${inputSize} → ${name} ≤ factor * (${name}Bound ${args}))`
    : `(${name} ≤ ${name}Bound ${args})`)
  return { quantifier: bigO ? '  ∃ factor cutoff : Nat, 0 < factor ∧' : '', limits: limits.join(' ∧ ') }
}

function oracleClaim(s: ProblemSpec, aw: string, lw: string) {
  const dim = (w: number | string) => w === '$address' ? aw : w === '$label' ? lw : typeof w === 'number' ? String(w) : 'p_' + w
  const assumption = s.assumption ? [`    (hwhen : ${leanPredicate(s.assumption.formula, () => 'f', '', dim)})`] : []
  return { assumption, goal: leanPredicate(s.claim!.formula, () => 'f', '', dim) }
}

export function exportProblemDefinitionLean(s: ProblemSpec, machine: string): string {
  const contract = problemLeanContract(s, true)
  const { out, hypotheses, aw, lw, ftype, binders } = contract
  const metered = Object.keys(s.resources).length > 0
  const sizeInputs = [...s.sizes.keys()].map(n => `(p_${n} : Nat) → `).join('')
  out.push('open CandidateMachine', '',
    '-- Supply the execution of a candidate built using the machine above.',
    '-- The candidate receives the public sizes and the oracle. The grader uses the hidden value.',
    `abbrev Execution := ${sizeInputs}${ftype} → ${metered ? 'List Metered' : 'Run'}`, '',
    ...solutionDefinitions(s, contract, { kind: 'problem' }))
  if (s.claim) {
    const { assumption, goal } = oracleClaim(s, aw, lw)
    out.push('-- Additional property of the problem oracle.', 'def OracleClaim : Prop :=',
      `  ∀ ${binders} (f : ${ftype})`, ...hypotheses, ...assumption, `    , ${goal}`, '')
  }
  out.push(`end QProblem_${s.name}`, '')
  return machine.trimEnd() + '\n\n' + out.slice(1).join('\n')
}

// The standalone contract takes an execution parameter. A paired proof refers to
// its compiled run and must also establish each circuit width constraint.
export function solutionDefinitions(s: ProblemSpec, contract: ReturnType<typeof problemLeanContract>,
  target: { kind: 'problem' } | { kind: 'candidate'; compatible: ReadonlySet<string> }) {
  const { binders, args, ftype, hypotheses, keyArgs, bounds } = contract
  const metered = Object.keys(s.resources).length > 0
  const standalone = target.kind === 'problem'
  const parameter = standalone ? ' (execution : Execution)' : ''
  const argument = standalone ? ' execution' : ''
  const inputs = [args, 'f'].filter(Boolean).join(' ')
  const execution = `execution ${inputs}`
  const standaloneOutcomes = metered ? `(${execution}).map Metered.outcome` : execution
  const outcomes = standalone ? standaloneOutcomes : `run ${inputs}`
  const constraints = target.kind === 'candidate' ? [...new Set([...bounds, ...target.compatible])] : bounds
  const valid = constraints.map(c => `(${c}) ∧ `).join('')
  const forall = [`  ∀ ${binders} (f : ${ftype})`, ...hypotheses]
  const budget = s.callBound ? `(some (queryBudget ${args}))` : 'none'
  const lines = [
    `instance ${binders} (answer : Nat) : Decidable (accepts ${keyArgs} answer) := by unfold accepts; infer_instance`, '',
    `def ${metered ? 'Correct' : 'Solves'}${parameter} : Prop :=`, ...forall,
    `    , ${valid}meets (${outcomes})`,
    `        (fun answer => decide (accepts ${keyArgs} answer)) requiredSuccess ${budget}`, '',
  ]
  if (metered) {
    const { quantifier, limits } = resourceLimitsLean(s, args)
    lines.push(`def ResourceBounds${parameter} : Prop :=`, quantifier, ...forall,
      `    , ${valid}AllCosts (${execution}) fun time space =>`, '      ' + limits, '',
      `def Solves${parameter} : Prop := Correct${argument} ∧ ResourceBounds${argument}`, '')
  }
  return lines
}

export function exportProblemLean(s: ProblemSpec): string {
  if (!s.claim) throw new Error('Add a prove statement after the success and resource requirements.')
  const { out, hypotheses, aw, lw, ftype, binders } = problemLeanContract(s)
  const { assumption, goal } = oracleClaim(s, aw, lw)
  out.push('', '-- Oracle property. The selected candidate carries the success and resource obligations.',
    `theorem claim ${binders} (f : ${ftype})`, ...hypotheses, ...assumption)
  const simp = s.rule.kind === 'relation' ? 'promise' : 'promise, key'
  out.push(`    : ${goal} := by`,
    `  simp only [${simp}] at hf`, '  try simp at *',
    '  all_goals first',
    '  | solve | simp (disch := first | omega | apply Nat.dvd_of_mod_eq_zero; assumption) [hf, BitVec.toNat_ofNat, Nat.pow_succ, Nat.mod_mod_of_dvd, Nat.add_mod_left, Nat.mod_eq_of_lt, if_pos, if_neg, *]',
    '  | solve | omega',
    '', `end QProblem_${s.name}`, '')
  return out.join('\n')
}
