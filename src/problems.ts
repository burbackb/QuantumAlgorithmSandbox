import { builtins, evaluate, expression, functionBody, Reader } from './specLanguage.ts'
import type { Expr, FunctionStatement, Helper } from './specLanguage.ts'
import { readClaimExpression, readPredicate, standardPredicates } from './proofPredicate.ts'

type OracleRule =
  | { kind: 'exact' | 'class'; x: string; expr: Expr }
  | { kind: 'relation'; x: string; y: string; expr: Expr }

export function validate(p: Reader, expr: Expr, names: string[], helpers: Map<string, Helper>) {
  switch (expr.kind) {
    case 'block':
      if (!validateBlock(p, expr.statements, names, [], helpers)) p.fail('A function block must return on every path.')
      break
    case 'variable':
      if (!names.includes(expr.name)) p.fail(`Unknown variable ${expr.name}.`)
      break
    case 'binary':
      validate(p, expr.left, names, helpers)
      validate(p, expr.right, names, helpers)
      break
    case 'call': {
      const arity = helpers.get(expr.name)?.params.length ?? builtins.get(expr.name)
      if (arity === undefined) p.fail(`Unknown function ${expr.name}.`)
      if (expr.args.length !== arity) p.fail(`${expr.name} expects ${arity} arguments.`)
      expr.args.forEach(arg => validate(p, arg, names, helpers))
      break
    }
    case 'all':
      validate(p, expr.body, [...names, expr.index], helpers)
      break
  }
}

function validateBlock(p: Reader, statements: FunctionStatement[], outer: string[], mutable: string[], helpers: Map<string, Helper>): boolean {
  const names = [...outer]
  const locals = [...mutable]
  let returns = false
  for (const statement of statements) {
    if (statement.kind === 'if') {
      validate(p, statement.condition, names, helpers)
      const yes = validateBlock(p, statement.yes, names, locals, helpers)
      const no = validateBlock(p, statement.no, names, locals, helpers)
      returns ||= yes && no
    } else if (statement.kind === 'for') {
      validate(p, statement.first, names, helpers)
      validate(p, statement.last, names, helpers)
      if (names.includes(statement.index)) p.fail(`Loop index ${statement.index} is already in scope.`)
      validateBlock(p, statement.body, [...names, statement.index], locals, helpers)
    } else {
      validate(p, statement.expr, names, helpers)
      if (statement.kind === 'return') returns = true
      else if (statement.kind === 'let') {
        if (names.includes(statement.name)) p.fail(`Variable ${statement.name} is already in scope.`)
        names.push(statement.name)
        locals.push(statement.name)
      } else if (!locals.includes(statement.name)) p.fail(`Only a local declared with let can be assigned: ${statement.name}.`)
    }
  }
  return returns
}

export function tableFor(rule: OracleRule, bindings: ReadonlyMap<string, number>, size: number, labels: number,
  helpers: Map<string, Helper>, fuel: { left: number }) {
  const vars = new Map(bindings)
  const keys: number[] = []
  if (rule.kind === 'relation') {
    const pairs = new Uint8Array(size * size)
    for (let x = 0; x < size; x++) {
      vars.set(rule.x, x)
      let first = -1
      for (let y = 0; y < size; y++) {
        vars.set(rule.y, y)
        if (evaluate(rule.expr, vars, helpers, fuel)) {
          pairs[x * size + y] = 1
          if (first < 0) first = y
        }
      }
      keys.push(first)
    }
    // A true equivalence relation equals equality of its classes' least members.
    for (let x = 0; x < size; x++) for (let y = 0; y < size; y++) {
      if (Boolean(pairs[x * size + y]) !== (keys[x] === keys[y]))
        throw new Error(`Oracle promise is not an equivalence relation at inputs ${x}, ${y}.`)
    }
  } else {
    for (let x = 0; x < size; x++) {
      vars.set(rule.x, x)
      keys.push(evaluate(rule.expr, vars, helpers, fuel))
    }
  }
  if (keys.every(k => k >= 0 && k < labels)) return keys
  if (rule.kind === 'exact') throw new Error(`Oracle output must be in 0..${labels - 1}.`)
  const distinct = new Map([...new Set(keys)].map((key, i) => [key, i]))
  if (distinct.size > labels) throw new Error('The oracle output range has too few distinct class labels.')
  return keys.map(key => distinct.get(key)!)
}

// Keep the mathematical specification independent of finite table construction.
export function readProblemSpec(source: string) {
  const p = new Reader(source)
  p.need('problem')
  const name = p.name()
  p.need('{')
  const sizes = new Map<string, number>()
  while (p.eat('size')) {
    const size = p.name()
    if (sizes.has(size)) p.fail(`Duplicate size parameter ${size}.`)
    p.need('preview')
    const preview = p.number()
    if (!preview) p.fail('A size preview must be positive.')
    sizes.set(size, preview)
  }
  const sizeNames = [...sizes.keys()]
  const bound = () => {
    const e = expression(p)
    validate(p, e, sizeNames, new Map())
    return e
  }
  function domain() {
    if (p.eat('UInt')) {
      p.need('[')
      const width = bound()
      p.need(']')
      return { kind: 'bits' as const, expr: width }
    }
    p.sequence(['0', '..'])
    return { kind: 'inclusive' as const, expr: bound() }
  }
  p.sequence(['given', 'oracle'])
  const oracle = p.name()
  if (['class', 'for'].includes(oracle)) p.fail('Choose an oracle name distinct from the promise keywords “class” and “for”.')
  p.need(':')
  if (sizes.has(oracle)) p.fail('Use distinct oracle and size names.')
  const input = domain()
  p.need('->')
  const outputDomain = domain()
  const relabeled = p.eat('up')
  if (relabeled) p.sequence(['to', 'relabeling'])
  const helpers = new Map<string, Helper>()
  while (p.eat('let')) {
    const fn = p.name()
    if (fn === oracle || fn === 'all' || builtins.has(fn) || helpers.has(fn)) p.fail(`Duplicate or reserved function ${fn}.`)
    p.need('(')
    const params = [p.name()]
    while (p.eat(',')) params.push(p.name())
    if (new Set(params).size !== params.length) p.fail('Use distinct function parameters.')
    p.need(')')
    const expr = functionBody(p)
    validate(p, expr, params, helpers)
    helpers.set(fn, { params, expr })
  }
  if (!p.eat('hidden')) p.need('find')
  const parameter = p.name()
  if (parameter === oracle || sizes.has(parameter)) p.fail('Use different names for the sizes, oracle and hidden value.')
  p.need('in')
  let hidden: { values: number[] } | { first: Expr; last: Expr }
  if (p.eat('{')) {
    const values = [p.number()]
    while (p.eat(',')) values.push(p.number())
    p.need('}')
    if (new Set(values).size !== values.length) p.fail('Each hidden value must be distinct.')
    hidden = { values }
  } else {
    const first = bound()
    p.need('..')
    hidden = { first, last: bound() }
  }
  const condition = p.eat('where') ? expression(p) : undefined
  if (condition) validate(p, condition, [...sizeNames, parameter], helpers)
  if (p.eat('such')) p.need('that')
  let rule: OracleRule
  let relationLast: Expr | undefined
  if (p.eat('for')) {
    p.need('all')
    const x = p.name()
    p.need(',')
    const y = p.name()
    p.need('in')
    if (p.eat('domain')) p.sequence(['(', oracle, ')'])
    else { p.sequence(['0', '..']); relationLast = bound() }
    p.sequence([':', oracle, '(', x, ')', '==', oracle, '(', y, ')', 'iff'])
    rule = { kind: 'relation', x, y, expr: expression(p) }
  } else {
    const isClass = p.eat('class')
    if (!isClass) p.need(oracle)
    p.need('(')
    const x = p.name()
    p.need(')')
    rule = { kind: isClass ? 'class' : 'exact', x, expr: functionBody(p) }
  }
  const names = [...sizeNames, parameter, rule.x]
  if (rule.kind === 'relation') names.push(rule.y)
  if (new Set([...names, oracle]).size !== names.length + 1) p.fail('Use distinct input, oracle and hidden-value names.')
  validate(p, rule.expr, names, helpers)

  let accept: { output: string; expr: Expr } | undefined
  if (p.eat('accept')) {
    const output = p.name()
    if (output === parameter || output === oracle || sizes.has(output)) p.fail('Use a distinct name for the candidate answer.')
    p.need('when')
    accept = { output, expr: expression(p) }
    validate(p, accept.expr, [...sizeNames, parameter, output], helpers)
  }
  p.sequence(['success', '>='])
  let numerator = String(p.number()), denominator = '1'
  if (p.eat('/')) denominator = String(p.number())
  else if (p.eat('.')) {
    const digits = p.word
    if (!/^\d+$/.test(digits)) p.fail('Expected decimal digits.')
    p.pos++
    numerator += digits
    denominator = '1' + '0'.repeat(digits.length)
  }
  const threshold = Number(numerator) / Number(denominator)
  if (!(threshold >= 0 && threshold <= 1) || BigInt(numerator) > BigInt(denominator)) p.fail('Success must be a probability from 0 to 1.')
  let callBound: Expr | undefined
  const resources: Partial<Record<'time' | 'space', { expr: Expr; text: string; asymptotic: boolean }>> = {}
  while (['calls', 'time', 'space'].includes(p.word)) {
    if (p.eat('calls')) {
      if (callBound) p.fail('Duplicate query bound.')
      p.sequence(['to', oracle, '<='])
      callBound = bound()
      continue
    }
    const name = p.name() as 'time' | 'space'
    if (resources[name]) p.fail(`Duplicate ${name} bound.`)
    p.need('<=')
    const start = p.offset
    const asymptotic = p.eat('O')
    if (asymptotic) {
      if (!sizes.size) p.fail('Big-O bounds require a size parameter.')
      p.need('(')
    }
    const expr = bound()
    if (asymptotic) p.need(')')
    resources[name] = { expr, asymptotic, text: p.source.slice(start, p.offset).trim() }
  }
  const predicates = standardPredicates()
  while (p.eat('predicate')) {
    const def = readPredicate(p)
    predicates.set(def.name, def)
  }
  const sig = [{ name: oracle, input: '$address', output: '$label' }]
  const claim = p.eat('prove') ? readClaimExpression(p, predicates, [...sizeNames, parameter], sig) : undefined
  const assumption = claim && p.eat('when') ? readClaimExpression(p, predicates, [...sizeNames, parameter], sig) : undefined
  p.need('}')
  if (p.word) p.fail('Unexpected text after the problem.')
  return { name, sizes, input, outputDomain, oracle, parameter, helpers, hidden, condition, rule, relationLast, accept,
    threshold, numerator, denominator, callBound, resources, claim, assumption,
    labelMode: rule.kind === 'exact' && !relabeled ? 'exact' as const : 'arbitrary' as const }
}

export type ProblemSpec = ReturnType<typeof readProblemSpec>

export function previewProblem(spec: ProblemSpec) {
  const { name, sizes, oracle, parameter, helpers, hidden, rule, accept, threshold, labelMode } = spec
  const fuel = { left: 5_000_000 }
  const bound = (expr: Expr) => {
    const n = evaluate(expr, sizes, helpers, fuel)
    if (n < 0 || !Number.isSafeInteger(n)) throw new Error('Preview bounds must be nonnegative safe integers.')
    return n
  }
  const cardinality = (d: ProblemSpec['input']) => d.kind === 'bits' ? 2 ** bound(d.expr) : bound(d.expr) + 1
  const size = cardinality(spec.input), labels = cardinality(spec.outputDomain)
  if (size < 2 || size > 256 || !Number.isInteger(Math.log2(size))) throw new Error('Use a power-of-two preview domain of 2 to 256 inputs.')
  if (!Number.isSafeInteger(labels)) throw new Error('The preview label range exceeds the integer limit.')
  if (spec.relationLast && bound(spec.relationLast) !== size - 1) throw new Error('An equivalence promise must cover the whole input domain.')
  let instances: number[]
  if ('values' in hidden) instances = hidden.values
  else {
    const first = bound(hidden.first), last = bound(hidden.last)
    if (last < first || last - first >= 65536) throw new Error('Use an ascending preview range of at most 65,536 hidden values.')
    instances = Array.from({ length: last - first + 1 }, (_, i) => first + i)
  }
  const bindings = (i: number) => new Map(sizes).set(parameter, i)
  if (spec.condition) instances = instances.filter(i => evaluate(spec.condition!, bindings(i), helpers, fuel))
  if (!instances.length) throw new Error('The problem must admit at least one hidden value.')
  const budget = spec.callBound ? bound(spec.callBound) : undefined
  const resourceLimits = Object.fromEntries(Object.entries(spec.resources).map(([key, limit]) =>
    [key, { value: limit.asymptotic ? undefined : bound(limit.expr), text: limit.text, asymptotic: limit.asymptotic }]))
  const tables = new Map<number, number[]>()
  for (const instance of instances) {
    try {
      tables.set(instance, tableFor(rule, bindings(instance), size, labels, helpers, fuel))
    } catch (issue) {
      throw new Error(`${parameter} = ${instance}: ${issue instanceof Error ? issue.message : issue}`)
    }
  }
  return { name, sizes, oracle, parameter, size, labels, instances, helpers, tables, accept, threshold, budget, resourceLimits, labelMode }
}

export const parseProblem = (source: string) => previewProblem(readProblemSpec(source))

export type Problem = ReturnType<typeof parseProblem>

export function representativeOracle(problem: Problem, instance: number) {
  const table = problem.tables.get(instance)
  if (!table) throw new Error(`Unknown ${problem.parameter} = ${instance}.`)
  return table
}

export function acceptsAnswer(problem: Problem, instance: number, answer: number) {
  if (!problem.accept) return instance === answer
  return Boolean(evaluate(problem.accept.expr, new Map(problem.sizes).set(problem.parameter, instance).set(problem.accept.output, answer), problem.helpers))
}
