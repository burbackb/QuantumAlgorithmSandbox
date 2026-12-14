import type { Span } from './qasm.ts'

export type RuleSource = Span & { text: string }
export type RuleTerm = { input: number; coefficient: Complex; source: RuleSource }
export type RuleRow = { source: RuleSource; terms: RuleTerm[] }
export type Complex = readonly [number, number]
export type Matrix = Complex[][]
export type Unitary =
  | { kind: 'primitive'; arity: number; name: string; angle?: number }
  | { kind: 'matrix'; arity: number; values: Matrix }
  | { kind: 'amplitude-rule'; arity: number; values: Matrix; rows: RuleRow[] }
  | { kind: 'basis'; arity: number; outputs: number[]; description: string }
  | { kind: 'sequence' | 'tensor'; arity: number; left: Unitary; right: Unitary }
  | { kind: 'adjoint' | 'control'; arity: number; inner: Unitary }
  | { kind: 'local'; arity: number; inner: Unitary; wires: number[] }
  | { kind: 'gate-shadow'; arity: number; gate: GateExpr }

export type GateExpr =
  | { kind: 'primitive'; arity: number; unitary: Extract<Unitary, { kind: 'primitive' }> }
  | { kind: 'abstract'; arity: number; unitary: Unitary }
  | { kind: 'sequence' | 'tensor'; arity: number; left: GateExpr; right: GateExpr }
  | { kind: 'adjoint' | 'control'; arity: number; inner: GateExpr }
  | { kind: 'local'; arity: number; inner: GateExpr; wires: number[] }

export const zero: Complex = [0, 0]
export const one: Complex = [1, 0]
export const add = ([a, b]: Complex, [c, d]: Complex): Complex => [a + c, b + d]
export const multiply = ([a, b]: Complex, [c, d]: Complex): Complex => [a * c - b * d, a * d + b * c]
export const scale = ([a, b]: Complex, k: number): Complex => [a * k, b * k]
export const magnitude = ([a, b]: Complex) => Math.hypot(a, b)
export const conjugate = ([a, b]: Complex): Complex => [a, -b]
export const phase = (angle: number): Complex => [Math.cos(angle), Math.sin(angle)]
export const epsilon = 1e-9
export const basisBits = (i: number, n: number) => i.toString(2).padStart(n, '0')

// In grouped mode the lane index supplies only the most significant prefix.
export function basisKet(index: number, wires: string[], prefixLength = wires.length) {
  const bits = basisBits(index, prefixLength)
  const factors: string[] = []
  let previous: string | undefined
  for (const [i, wire] of wires.entries()) {
    const register = wire.split('[')[0]
    if (register !== previous) factors.push('')
    if (i < prefixLength) factors[factors.length - 1] += bits[i]
    else if (i === prefixLength || register !== previous) factors[factors.length - 1] += '…'
    previous = register
  }
  return factors.map(factor => `|${factor}⟩`).join('')
}

// Wire shifts are ordered most significant first in each oracle register.
export function applyOracle(state: Complex[], address: number[], target: number[], values: readonly number[],
  contribution?: (input: number, output: number, value: Complex) => void) {
  return state.map((_, output) => {
    const x = address.reduce((bits, shift) => bits * 2 + ((output >> shift) & 1), 0)
    const mask = target.reduce((bits, shift, i) => bits | (((values[x] >> (target.length - i - 1)) & 1) << shift), 0)
    const input = output ^ mask
    if (contribution && magnitude(state[input]) > epsilon) contribution(input, output, state[input])
    return state[input]
  })
}

export function gateShadow(gate: GateExpr): Unitary {
  switch (gate.kind) {
    case 'primitive': case 'abstract': return gate.unitary
    case 'sequence': case 'tensor': return { ...gate, left: gateShadow(gate.left), right: gateShadow(gate.right) }
    case 'local': case 'adjoint': case 'control': return { ...gate, inner: gateShadow(gate.inner) }
  }
}

function primitive(name: string, theta = 0): Matrix {
  const n = Math.SQRT1_2
  const x: Matrix = [[zero, one], [one, zero]]
  const y: Matrix = [[zero, [0, -1]], [[0, 1], zero]]
  const z: Matrix = [[one, zero], [zero, [-1, 0]]]
  const c = Math.cos(theta / 2), s = Math.sin(theta / 2)
  switch (name) {
    case 'i': return [[one, zero], [zero, one]]
    case 'h': return [[[n, 0], [n, 0]], [[n, 0], [-n, 0]]]
    case 'x': return x
    case 'y': return y
    case 'z': return z
    case 's': case 'sdg': case 't': case 'tdg': case 'p': {
      const angles: Record<string, number> = { s: Math.PI / 2, sdg: -Math.PI / 2, t: Math.PI / 4, tdg: -Math.PI / 4, p: theta }
      return [[one, zero], [zero, phase(angles[name])]]
    }
    case 'rx': return [[[c, 0], [0, -s]], [[0, -s], [c, 0]]]
    case 'ry': return [[[c, 0], [-s, 0]], [[s, 0], [c, 0]]]
    case 'rz': return [[phase(-theta / 2), zero], [zero, phase(theta / 2)]]
    case 'cx': return controlledMatrix(x)
    case 'cy': return controlledMatrix(y)
    case 'cz': return controlledMatrix(z)
    case 'ccx': return controlledMatrix(controlledMatrix(x))
    case 'swap': return permutationMatrix([0, 2, 1, 3])
    default: throw new Error(`Unknown primitive ${name}.`)
  }
}

function controlledMatrix(inner: Matrix): Matrix {
  const n = inner.length
  return Array.from({ length: n * 2 }, (_, row) => Array.from({ length: n * 2 }, (_, col) =>
    row >= n && col >= n ? inner[row - n][col - n] : row === col ? one : zero))
}

function permutationMatrix(outputs: number[]): Matrix {
  return outputs.map((_, row) => outputs.map(destination => destination === row ? one : zero))
}

export function applyLocal(state: Complex[], matrix: Matrix, wires: number[], qubits: number,
  contribution?: (output: number, input: number, term: Complex, source?: RuleSource) => void,
  ruleRows?: RuleRow[]) {
  const masks = wires.map(wire => 1 << (qubits - wire - 1))
  const combinedMask = masks.reduce((mask, bit) => mask | bit, 0)
  const offsets = matrix.map((_, index) => masks.reduce((offset, bit, k) =>
    offset | (index & (1 << (masks.length - k - 1)) ? bit : 0), 0))
  const result = Array<Complex>(state.length).fill(zero)
  for (let rest = 0; rest < state.length; rest++) {
    if (rest & combinedMask) continue
    for (let row = 0; row < offsets.length; row++) {
      const output = rest | offsets[row]
      let sum = zero
      for (let col = 0; col < offsets.length; col++) {
        const input = rest | offsets[col]
        const term = multiply(matrix[row][col], state[input])
        sum = add(sum, term)
        if (!ruleRows && contribution && magnitude(term) > epsilon) contribution(output, input, term)
      }
      if (contribution && ruleRows) for (const term of ruleRows[row].terms) {
        const input = rest | offsets[term.input]
        const value = multiply(term.coefficient, state[input])
        if (magnitude(value) > epsilon) contribution(output, input, value, term.source)
      }
      result[output] = sum
    }
  }
  return result
}

export const maxMatrixQubits = 6
export function toMatrix(unitary: Unitary): Matrix {
  if (unitary.arity > maxMatrixQubits) throw new Error(`Matrix evaluation supports up to ${maxMatrixQubits} qubits per operator.`)
  switch (unitary.kind) {
    case 'primitive': return primitive(unitary.name, unitary.angle)
    case 'gate-shadow': return toMatrix(gateShadow(unitary.gate))
    case 'matrix': case 'amplitude-rule': return unitary.values
    case 'basis': return permutationMatrix(unitary.outputs)
    case 'adjoint': {
      const inner = toMatrix(unitary.inner)
      return inner.map((row, i) => row.map((_, j) => conjugate(inner[j][i])))
    }
    case 'control': return controlledMatrix(toMatrix(unitary.inner))
    case 'sequence': {
      const left = toMatrix(unitary.left), right = toMatrix(unitary.right)
      return right.map(row => row.map((_, j) => row.reduce((sum, value, k) => add(sum, multiply(value, left[k][j])), zero)))
    }
    case 'tensor': {
      const left = toMatrix(unitary.left), right = toMatrix(unitary.right)
      return left.flatMap(a => right.map(b => a.flatMap(x => b.map(y => multiply(x, y)))))
    }
    case 'local': {
      const inner = toMatrix(unitary.inner)
      const size = 2 ** unitary.arity
      const columns = Array.from({ length: size }, (_, column) => applyLocal(
        Array.from({ length: size }, (_, row) => row === column ? one : zero), inner, unitary.wires, unitary.arity))
      return columns.map((_, row) => columns.map(column => column[row]))
    }
  }
}

export function isUnitary(matrix: Matrix) {
  return matrix.every((row, i) => matrix.every((other, j) => {
    const dot = row.reduce((sum, value, k) => add(sum, multiply(value, conjugate(other[k]))), zero)
    return magnitude(add(dot, i === j ? [-1, 0] : zero)) < epsilon
  }))
}

export function describeUnitary(unitary: Unitary): string {
  switch (unitary.kind) {
    case 'gate-shadow': return describeUnitary(gateShadow(unitary.gate))
    case 'primitive': {
      switch (unitary.name) {
        case 'h': return "a′(0,r) = (a(0,r) + a(1,r))/√2; a′(1,r) = (a(0,r) − a(1,r))/√2"
        case 'cx': return "a′(c,t,r) = a(c,t XOR c,r)"
        case 'p': case 's': case 'sdg': case 't': case 'tdg': return "a′(0,r) = a(0,r); a′(1,r) = exp(iθ) · a(1,r)"
        default: return `a′(y) = Σₓ ⟨y|${unitary.name.toUpperCase()}|x⟩ a(x)`
      }
    }
    case 'basis': return unitary.description
    case 'matrix': return 'Each output is the dot product of its matrix row and the input amplitudes.'
    case 'amplitude-rule': return 'Select an output lane to inspect its amplitude equation and source terms.'
    case 'local': return `On local wires [${unitary.wires.join(', ')}]: ${describeUnitary(unitary.inner)}`
    case 'sequence': return `(${describeUnitary(unitary.left)}) then (${describeUnitary(unitary.right)})`
    case 'tensor': return `(${describeUnitary(unitary.left)}) ⊗ (${describeUnitary(unitary.right)})`
    case 'adjoint': return `Conjugate transpose of (${describeUnitary(unitary.inner)})`
    case 'control': return `Control 0 passes through. Control 1 applies (${describeUnitary(unitary.inner)}).`
  }
}

export function formatComplex([real, imaginary]: Complex) {
  const format = (value: number) => Math.abs(value) < epsilon ? '0' : Number(value.toFixed(4)).toString()
  if (Math.abs(imaginary) < epsilon) return format(real)
  if (Math.abs(real) < epsilon) return `${format(imaginary)}i`
  return `${format(real)} ${imaginary < 0 ? '−' : '+'} ${format(Math.abs(imaginary))}i`
}
