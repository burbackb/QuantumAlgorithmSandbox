import { expression, Reader } from './specLanguage.ts'
import type { Expr } from './specLanguage.ts'
import prelude from './proofPrelude.json' with { type: 'json' }

type Width = number | string
type Oracle = { name: string; input: Width; output: Width }
type Term = { width?: Width } & (
  { kind: 'constant'; value: number } | { kind: 'parameter' | 'bound' | 'bit'; name: string }
  | { kind: 'cast'; inner: Term; width: Width } | { kind: 'unsigned'; inner: Term }
  | { kind: 'lookup'; oracle: Oracle; index: Term }
  | { kind: 'arithmetic'; op: string; left: Term; right: Term }
)
export type Formula =
  | { kind: 'compare'; op: string; left: Term; right: Term }
  | { kind: 'logic'; op: 'and' | 'or'; left: Formula; right: Formula }
  | { kind: 'forall'; index: string; width: Width; body: Formula }
type Binding = Term | Formula | { kind: 'oracle'; oracle: Oracle }
type Body = { binders: { index: string; oracle: string }[]; expr: Expr }
type Definition = { name: string; params: string[]; body: Body }
export type ClaimExpression = { formula: Formula; text: string }

function readBody(p: Reader): Body {
  const binders: Body['binders'] = []
  while (p.eat('forall')) {
    const index = p.name()
    p.sequence(['in', 'domain', '('])
    const oracle = p.name()
    p.sequence([')', ':'])
    binders.push({ index, oracle })
  }
  return { binders, expr: expression(p) }
}

export function readPredicate(p: Reader): Definition {
  const name = p.name()
  p.need('(')
  const params: string[] = []
  if (!p.eat(')')) {
    do { params.push(p.name()) } while (p.eat(','))
    p.need(')')
  }
  if (new Set(params).size !== params.length) p.fail('Predicate parameters must be distinct.')
  p.need('=')
  return { name, params, body: readBody(p) }
}

export function standardPredicates() {
  return new Map(prelude.map(text => {
    const p = new Reader(text)
    p.need('predicate')
    const def = readPredicate(p)
    return [def.name, def] as const
  }))
}

export function readClaimExpression(p: Reader, definitions: Map<string, Definition>, parameters: string[], oracles: Oracle[], bit?: string): ClaimExpression {
  const start = p.offset
  const body = readBody(p)
  const end = p.tokens[p.pos - 1]
  const globals = new Map<string, Binding>()
  for (const name of parameters) globals.set(name, { kind: 'parameter', name })
  for (const oracle of oracles) globals.set(oracle.name, { kind: 'oracle', oracle })
  if (bit) globals.set(bit, { kind: 'bit', name: bit, width: 1 })
  let nextIndex = 0
  let fuel = 10000
  function prop(v: Binding): Formula {
    if (v.kind === 'compare' || v.kind === 'logic' || v.kind === 'forall') return v
    return p.fail('Expected a true/false predicate expression.')
  }
  function term(v: Binding): Term {
    if (v.kind === 'compare' || v.kind === 'logic' || v.kind === 'forall' || v.kind === 'oracle')
      return p.fail('Expected a numeric expression.')
    return v
  }
  function atWidth(t: Term, width?: Width): Term {
    if (width === undefined || t.width === width) return t
    if (t.width !== undefined) return p.fail('Predicate operands have different bit widths.')
    return { kind: 'cast', inner: t, width }
  }
  function compileBody(b: Body, env: Map<string, Binding>, stack: string[]): Formula {
    const local = new Map(env)
    const indices = b.binders.map(({ index, oracle }) => {
      const g = local.get(oracle)
      if (g?.kind !== 'oracle') return p.fail(`Unknown oracle ${oracle} in domain().`)
      if (local.has(index)) return p.fail(`Quantifier variable ${index} is already in scope.`)
      const name = 'i' + nextIndex++
      local.set(index, { kind: 'bound', name, width: g.oracle.input })
      return { index: name, width: g.oracle.input }
    })
    const result = prop(compile(b.expr, local, stack))
    return indices.reduceRight<Formula>((body, binder) => ({ kind: 'forall', ...binder, body }), result)
  }
  function compile(e: Expr, env: Map<string, Binding>, stack: string[]): Binding {
    if (--fuel < 0) return p.fail('Predicate expansion limit exceeded.')
    if (e.kind === 'constant') return { kind: 'constant', value: e.value }
    if (e.kind === 'variable') return env.get(e.name) ?? p.fail(`Unknown predicate variable ${e.name}.`)
    if (e.kind === 'call') {
      const args = e.args.map(arg => compile(arg, env, stack))
      const fn = env.get(e.name)
      if (fn?.kind === 'oracle') {
        if (args.length !== 1) return p.fail('Oracle lookup takes one address.')
        return { kind: 'lookup', oracle: fn.oracle, index: atWidth(term(args[0]), fn.oracle.input), width: fn.oracle.output }
      }
      const def = definitions.get(e.name)
      if (!def || fn) return p.fail(`Unknown predicate function ${e.name}.`)
      if (args.length !== def.params.length) return p.fail(`${def.name} expects ${def.params.length} arguments.`)
      if (stack.includes(def.name)) return p.fail(`Recursive predicate ${def.name}.`)
      return compileBody(def.body, new Map(def.params.map((name, i) => [name, args[i]])), [...stack, def.name])
    }
    if (e.kind !== 'binary') return p.fail('Use comparisons and forall x in domain(f): in proof predicates.')
    const a = compile(e.left, env, stack), b = compile(e.right, env, stack)
    if (e.op === 'and' || e.op === 'or') return { kind: 'logic', op: e.op, left: prop(a), right: prop(b) }
    const l = term(a), r = term(b)
    if (e.op === '^' && (l.width !== undefined || r.width !== undefined)) return p.fail('Predicate powers require natural operands.')
    if (['+', '-', '*', '^'].includes(e.op)) {
      const width = l.width ?? r.width
      return { kind: 'arithmetic', op: e.op, left: atWidth(l, width), right: atWidth(r, width), width }
    }
    if (['==', '!=', '<', '<=', '>', '>='].includes(e.op)) {
      // Compare unsigned values without truncating a larger literal or parameter.
      const unsigned = (t: Term): Term => t.width === undefined ? t : { kind: 'unsigned', inner: t }
      return { kind: 'compare', op: e.op, left: l.width === r.width ? l : unsigned(l), right: l.width === r.width ? r : unsigned(r) }
    }
    return p.fail(`Unsupported predicate operator ${e.op}.`)
  }
  const formula = compileBody(body, globals, [])
  // Substitution can reuse an argument many times. Bound the expanded output
  // before either backend walks it, including shared subexpressions.
  const pending: (Term | Formula)[] = [formula]
  for (let visited = 0; pending.length; visited++) {
    if (visited >= 10000) return p.fail('Predicate expansion limit exceeded.')
    const node = pending.pop()!
    if ('left' in node) pending.push(node.left, node.right)
    else if ('inner' in node) pending.push(node.inner)
    else if (node.kind === 'lookup') pending.push(node.index)
    else if (node.kind === 'forall') pending.push(node.body)
  }
  return { formula, text: p.source.slice(start, end.index + end[0].length).trim() }
}

export function evaluateCondition(formula: Formula, params: Map<string, number>, tables: Map<string, readonly number[]>): boolean {
  const indices = new Map<string, bigint>()
  const bits = (w: Width) => typeof w === 'number' ? w : params.get(w)!
  let fuel = 1000000
  function evaluateTerm(t: Term): bigint {
    if (--fuel < 0) throw new Error('Predicate preview evaluation limit exceeded.')
    switch (t.kind) {
      case 'constant': return BigInt(t.value)
      case 'parameter': return BigInt(params.get(t.name)!)
      case 'bound': return indices.get(t.name)!
      case 'bit': throw new Error('Measurement bits cannot occur in a preview assumption.')
      case 'cast': return BigInt.asUintN(bits(t.width), evaluateTerm(t.inner))
      case 'unsigned': return evaluateTerm(t.inner)
      case 'lookup': return BigInt(tables.get(t.oracle.name)![Number(evaluateTerm(t.index))])
      case 'arithmetic': {
        const a = evaluateTerm(t.left), b = evaluateTerm(t.right)
        if (t.op === '^' && b * BigInt(a.toString(2).length) > 4096n) throw new Error('Power exceeds the predicate preview limit.')
        if (t.op === '^') return a ** b
        const v = t.op === '+' ? a + b : t.op === '-' ? a - b : a * b
        return t.width === undefined ? (v < 0n ? 0n : v) : BigInt.asUintN(bits(t.width), v)
      }
    }
  }
  function holds(f: Formula): boolean {
    if (--fuel < 0) throw new Error('Predicate preview evaluation limit exceeded.')
    if (f.kind === 'logic') return f.op === 'and' ? holds(f.left) && holds(f.right) : holds(f.left) || holds(f.right)
    if (f.kind === 'forall') {
      for (let i = 0; i < 2 ** bits(f.width); i++) {
        indices.set(f.index, BigInt(i))
        if (!holds(f.body)) return false
      }
      return true
    }
    const a = evaluateTerm(f.left), b = evaluateTerm(f.right)
    switch (f.op) {
      case '==': return a === b
      case '!=': return a !== b
      case '<': return a < b
      case '<=': return a <= b
      case '>': return a > b
      default: return a >= b
    }
  }
  return holds(formula)
}

export function leanPredicate(formula: Formula, oracleName: (id: string) => string, measured: string,
  dim = (w: Width) => typeof w === 'number' ? String(w) : 'p_' + w): string {
  function term(t: Term): string {
    switch (t.kind) {
      case 'constant': return `(${t.value} : Nat)`
      case 'parameter': return 'p_' + t.name
      case 'bound': return t.name
      case 'bit': return measured
      case 'cast': return `(BitVec.ofNat ${dim(t.width)} ${term(t.inner)})`
      case 'unsigned': return `(${term(t.inner)}).toNat`
      case 'lookup': return `(${oracleName(t.oracle.name)} ${term(t.index)})`
      case 'arithmetic': return `(${term(t.left)} ${t.op} ${term(t.right)})`
    }
  }
  function emit(f: Formula): string {
    if (f.kind === 'forall') return `(∀ ${f.index} : BitVec ${dim(f.width)}, ${emit(f.body)})`
    if (f.kind === 'logic') return `(${emit(f.left)} ${f.op === 'and' ? '∧' : '∨'} ${emit(f.right)})`
    const op = ({ '==': '=', '!=': '≠', '<=': '≤', '>=': '≥' } as Record<string, string>)[f.op] ?? f.op
    return `(${term(f.left)} ${op} ${term(f.right)})`
  }
  return emit(formula)
}
