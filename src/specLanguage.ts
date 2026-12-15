// Offsets let the kernel compiler pass QSpec expressions, including nested
// AmplitudeRule blocks, through to the same parser used by the circuit editor.
export class Reader {
  source: string
  original: string
  tokens: RegExpExecArray[]
  pos = 0
  constructor(source: string) {
    this.original = source
    this.source = source.replace(/#[^\n]*|\/\/[^\n]*|\/\*[\s\S]*?\*\//g, m => m.replace(/[^\n]/g, ' '))
    this.tokens = [...this.source.matchAll(/[A-Za-z_]\w*|\d+|\.\.|->|==|!=|>=|<=|\S/g)]
  }
  get word() { return this.tokens[this.pos]?.[0] ?? '' }
  get offset() { return this.tokens[this.pos]?.index ?? this.source.length }
  fail(message: string): never {
    throw new Error(`Line ${this.source.slice(0, this.offset).split('\n').length}: ${message}`)
  }
  eat(word: string) { if (this.word !== word) return false; this.pos++; return true }
  need(word: string) { if (!this.eat(word)) this.fail(`Expected “${word}”.`) }
  name() {
    const word = this.word
    if (!/^[A-Za-z_]\w*$/.test(word)) this.fail('Expected a name.')
    this.pos++
    return word
  }
  number() {
    const word = this.word
    if (!/^\d+$/.test(word) || !Number.isSafeInteger(Number(word))) this.fail('Expected a nonnegative integer.')
    this.pos++
    return Number(word)
  }
  sequence(words: string[]) { for (const word of words) this.need(word) }
  blockSource() {
    const start = this.offset + 1
    this.need('{')
    let depth = 1
    while (this.word) {
      if (this.word === '}' && --depth === 0) {
        const body = this.original.slice(start, this.offset)
        this.pos++
        return body
      }
      if (this.word === '{') depth++
      this.pos++
    }
    return this.fail('Expected a closing brace.')
  }
}

export type Expr = { kind: 'constant'; value: number } | { kind: 'variable'; name: string }
  | { kind: 'block'; statements: FunctionStatement[] }
  | { kind: 'all'; index: string; first: number; last: number; body: Expr }
  | { kind: 'call'; name: string; args: Expr[] } | { kind: 'binary'; op: string; left: Expr; right: Expr }
const precedence = new Map([['or', 1], ['and', 2], ['>=', 3], ['<=', 3], ['==', 3], ['!=', 3], ['>', 3], ['<', 3],
  ['+', 4], ['-', 4], ['*', 5], ['/', 5], ['div', 5], ['mod', 5], ['^', 6]])
export const builtins = new Map([['min', 2], ['max', 2], ['gcd', 2], ['lcm', 2], ['bit', 2], ['xor', 2], ['bitLength', 1]])

export type FunctionStatement = { kind: 'let' | 'assign'; name: string; expr: Expr }
  | { kind: 'return'; expr: Expr }
  | { kind: 'if'; condition: Expr; yes: FunctionStatement[]; no: FunctionStatement[] }
  | { kind: 'for'; index: string; first: Expr; last: Expr; body: FunctionStatement[] }

function functionBlock(p: Reader): FunctionStatement[] {
  p.need('{')
  const statements: FunctionStatement[] = []
  while (!p.eat('}')) {
    if (p.eat('return')) statements.push({ kind: 'return', expr: expression(p) })
    else if (p.eat('if')) {
      const condition = expression(p)
      const yes = functionBlock(p)
      statements.push({ kind: 'if', condition, yes, no: p.eat('else') ? functionBlock(p) : [] })
    } else if (p.eat('for')) {
      const index = p.name()
      p.need('in')
      const first = expression(p)
      p.need('..')
      const last = expression(p)
      statements.push({ kind: 'for', index, first, last, body: functionBlock(p) })
    } else {
      const kind = p.eat('let') ? 'let' : 'assign'
      const name = p.name()
      p.need('=')
      statements.push({ kind, name, expr: expression(p) })
    }
    p.eat(';')
  }
  return statements
}

export function functionBody(p: Reader): Expr {
  if (p.word !== '{') p.need('=')
  return p.word === '{' ? { kind: 'block', statements: functionBlock(p) } : expression(p)
}

export function expression(p: Reader, minimum = 1): Expr {
  let left: Expr
  if (p.eat('(')) { left = expression(p); p.need(')') }
  else if (p.eat('-')) left = { kind: 'binary', op: '-', left: { kind: 'constant', value: 0 }, right: expression(p, 6) }
  else if (/^\d+$/.test(p.word)) left = { kind: 'constant', value: p.number() }
  else {
    const name = p.name()
    if (name === 'all' && p.eat('(')) {
      const index = p.name()
      p.need('in')
      const first = p.number()
      p.need('..')
      const last = p.number()
      if (last < first || last - first >= 256) p.fail('Use an ascending all() range of at most 256 values.')
      p.need(',')
      left = { kind: 'all', index, first, last, body: expression(p) }
      p.need(')')
    } else if (p.eat('(')) {
      const args: Expr[] = []
      if (!p.eat(')')) {
        do { args.push(expression(p)) } while (p.eat(','))
        p.need(')')
      }
      left = { kind: 'call', name, args }
    } else left = { kind: 'variable', name }
  }
  while ((precedence.get(p.word) ?? 0) >= minimum) {
    const op = p.word
    p.pos++
    left = { kind: 'binary', op, left, right: expression(p, precedence.get(op)! + (op === '^' ? 0 : 1)) }
  }
  return left
}

export type Helper = { params: string[]; width?: number; expr: Expr }
function gcd(a: number, b: number) {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b) [a, b] = [b, a % b]
  return a
}

export function evaluate(expr: Expr, vars: Map<string, number>, helpers: Map<string, Helper>,
  fuel = { left: 200000 }, stack: string[] = []): number {
  if (--fuel.left < 0) throw new Error('Expression evaluation limit exceeded.')
  if (expr.kind === 'constant') return expr.value
  if (expr.kind === 'block') {
    // Each function invocation owns its variables. Nested blocks can update
    // enclosing locals, and discard their own declarations on exit.
    const local = new Map(vars)
    const valueOf = (e: Expr) => evaluate(e, local, helpers, fuel, stack)
    function run(statements: FunctionStatement[]): number | undefined {
      const declared: string[] = []
      for (const statement of statements) {
        if (--fuel.left < 0) throw new Error('Expression evaluation limit exceeded.')
        if (statement.kind === 'return') return valueOf(statement.expr)
        if (statement.kind === 'if') {
          const result = run(valueOf(statement.condition) ? statement.yes : statement.no)
          if (result !== undefined) return result
        } else if (statement.kind === 'for') {
          const first = valueOf(statement.first)
          const last = valueOf(statement.last)
          if (last - first >= 256) throw new Error('A for loop can visit at most 256 values.')
          for (let i = first; i <= last; i++) {
            if (--fuel.left < 0) throw new Error('Expression evaluation limit exceeded.')
            local.set(statement.index, i)
            const result = run(statement.body)
            if (result !== undefined) return result
          }
          local.delete(statement.index)
        } else {
          local.set(statement.name, valueOf(statement.expr))
          if (statement.kind === 'let') declared.push(statement.name)
        }
      }
      for (const name of declared) local.delete(name)
    }
    const result = run(expr.statements)
    if (result === undefined) throw new Error('A function must return an integer on every path.')
    return result
  }
  if (expr.kind === 'variable') {
    const value = vars.get(expr.name)
    if (value === undefined) throw new Error(`Unknown variable ${expr.name}.`)
    return value
  }
  if (expr.kind === 'all') {
    const local = new Map(vars)
    for (let i = expr.first; i <= expr.last; i++) {
      local.set(expr.index, i)
      if (!evaluate(expr.body, local, helpers, fuel, stack)) return 0
    }
    return 1
  }
  let result: number
  if (expr.kind === 'binary') {
    const a = evaluate(expr.left, vars, helpers, fuel, stack)
    if (expr.op === 'and' && !a) return 0
    if (expr.op === 'or' && a) return 1
    const b = evaluate(expr.right, vars, helpers, fuel, stack)
    switch (expr.op) {
      case '+': result = a + b; break
      case '-': result = a - b; break
      case '*': result = a * b; break
      case '^':
        if (b < 0) throw new Error('Use a nonnegative integer exponent.')
        result = a ** b; break
      case '/': result = a / b; break
      case 'div': result = Math.floor(a / b); break
      case 'mod': result = a % b; break
      case '==': return Number(a === b)
      case '!=': return Number(a !== b)
      case 'and': case 'or': return Number(Boolean(b))
      case '>=': return Number(a >= b)
      case '<=': return Number(a <= b)
      case '>': return Number(a > b)
      default: return Number(a < b)
    }
  } else {
    const args = expr.args.map(e => evaluate(e, vars, helpers, fuel, stack))
    const helper = helpers.get(expr.name)
    if (helper) {
      if (args.length !== helper.params.length) throw new Error(`${expr.name} expects ${helper.params.length} arguments.`)
      if (helper.width !== undefined && (args[0] < 0 || args[0] >= 2 ** helper.width))
        throw new Error(`${expr.name} expects one UInt${helper.width} argument.`)
      if (stack.includes(expr.name)) throw new Error('Recursive classical helpers are unsupported.')
      return evaluate(helper.expr, new Map(helper.params.map((name, i) => [name, args[i]])), helpers, fuel, [...stack, expr.name])
    }
    const [a, b] = args
    const arity = builtins.get(expr.name)
    if (arity !== undefined && args.length !== arity) throw new Error(`${expr.name} expects ${arity} arguments.`)
    switch (expr.name) {
      case 'bitLength':
        if (a < 0) throw new Error('bitLength requires a nonnegative integer.')
        return a === 0 ? 0 : BigInt(a).toString(2).length
      case 'max': return Math.max(a, b)
      case 'bit':
        if (a < 0 || b < 0) throw new Error('bit(value, index) requires nonnegative arguments.')
        return Math.floor(a / 2 ** b) % 2
      case 'xor': result = Number(BigInt(a) ^ BigInt(b)); break
      case 'min': return Math.min(a, b)
      case 'gcd': return gcd(a, b)
      case 'lcm': result = a && b ? Math.abs((a / gcd(a, b)) * b) : 0; break
      default: throw new Error(`Unknown classical function ${expr.name}.`)
    }
  }
  if (!Number.isSafeInteger(result)) throw new Error('Classical arithmetic must produce a safe integer.')
  return result
}

