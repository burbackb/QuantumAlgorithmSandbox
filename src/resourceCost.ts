import type { Expr } from './specLanguage.ts'

// The same cost rules instantiate with concrete preview widths or symbolic Lean terms.
type Arithmetic<T> = {
  lit: (n: number) => T; add: (a: T, b: T) => T; max: (a: T, b: T) => T; mul: (a: T, b: T) => T; pow2: (a: T) => T
}
export const concrete: Arithmetic<number> = { lit: n => n, add: (a, b) => a + b, max: Math.max, mul: (a, b) => a * b, pow2: a => 2 ** a }
export const symbolic: Arithmetic<string> = {
  lit: String, add: (a, b) => `(${a} + ${b})`, max: (a, b) => `(max ${a} ${b})`, mul: (a, b) => `(${a} * ${b})`,
  pow2: a => `(2 ^ ${a})`,
}

type Cost<T> = { time: T; space: T; width: T; upper?: T }

export function liveBits<T>(widths: Map<string, T>, a: Arithmetic<T>) {
  return [...widths.values()].reduce(a.add, a.lit(0))
}

// Two matrix buffers, triangular pivots and scratch for binary elimination.
export function eliminationSpace<T>(w: T, rows: T, a: Arithmetic<T>) {
  return a.mul(a.add(w, a.lit(1)), a.add(a.mul(a.lit(2), rows), a.add(w, a.lit(4))))
}

export function expressionCost<T>(e: Expr, widths: Map<string, T>, a: Arithmetic<T>): Cost<T> {
  const one = a.lit(1)
  if (e.kind === 'variable' || e.kind === 'constant') {
    const w = e.kind === 'constant' ? a.lit(BigInt(e.value).toString(2).length) : widths.get(e.name)
    if (w === undefined) throw new Error('Unbound variable in resource expression.')
    return { width: w, time: w, space: w, upper: e.kind === 'constant' ? a.lit(e.value) : undefined }
  }
  const op = e.kind === 'binary' ? e.op : e.kind === 'call' ? e.name : ''
  const args = e.kind === 'binary' ? [e.left, e.right] : e.kind === 'call' ? e.args : []
  if (op === 'bitLength' && args.length === 1) {
    const x = expressionCost(args[0], widths, a)
    const scan = a.add(x.width, x.width)
    return { width: x.width, time: a.add(x.time, scan), space: a.max(x.space, scan), upper: x.width }
  }
  const shift = op === '^' && args[0].kind === 'constant' && args[0].value === 2
  if (args.length !== 2 || !(shift || ['+', '*', '==', '!=', '<', '>', '<=', '>=', 'min', 'max', 'xor'].includes(op)))
    throw new Error(`No time/space cost rule for ${op || e.kind}.`)
  const left = expressionCost(args[0], widths, a), right = expressionCost(args[1], widths, a)
  const both = a.add(left.width, right.width), widest = a.max(left.width, right.width)
  const width = shift ? (right.upper === undefined ? a.pow2(right.width) : a.add(right.upper, one)) :
    op === '*' ? both : op === '+' ? a.add(widest, one) : ['min', 'max', 'xor'].includes(op) ? widest : one
  const storage = a.add(both, width)
  // One scan over operands and destination. Multiplication also charges for its bit products.
  const work = op === '*' ? a.add(storage, a.mul(left.width, right.width)) : storage
  return { width, time: a.add(a.add(left.time, right.time), work),
    space: a.max(left.space, a.max(a.add(left.width, right.space), storage)) }
}
