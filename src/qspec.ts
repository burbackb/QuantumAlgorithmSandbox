import { gates } from './qasm.ts'
import type { Edit, Span } from './qasm.ts'
import {
  add, applyLocal, epsilon, formatComplex, gateShadow, isUnitary, magnitude,
  maxMatrixQubits, multiply, one, phase, scale, toMatrix, zero,
} from './shadow.ts'
import type { Complex, GateExpr, Matrix, RuleRow, RuleTerm, Unitary } from './shadow.ts'
import { Reader } from './specLanguage.ts'
import { readProofCircuit, previewCircuit } from './proofCircuit.ts'
import type { ProofCircuit } from './proofCircuit.ts'
import type { Problem } from './problems.ts'
import type { CandidateBlock, Width } from './candidateBlock.ts'

export type StateExpr =
  | { kind: 'ket'; arity: number; bits: string }
  | { kind: 'amplitudes'; arity: number; entries: Complex[] }
  | { kind: 'scaled'; arity: number; factor: Complex; state: StateExpr }
  | { kind: 'sum' | 'tensor'; arity: number; left: StateExpr; right: StateExpr }
  | { kind: 'action'; arity: number; unitary: Unitary; state: StateExpr }

type Value =
  | { type: 'Linear'; value: RuleTerm[] }
  | { type: 'Gate'; value: GateExpr }
  | { type: 'Unitary'; value: Unitary }
  | { type: 'State'; value: StateExpr }
  | { type: 'Matrix'; value: Matrix }
  | { type: 'Scalar'; value: Complex }
  | { type: 'BasisAction'; value: Extract<Unitary, { kind: 'basis' }> }
  | { type: 'Amplitudes'; value: Complex[] }

export type Operation = Span & {
  gate: string
  expression: string
  wires: string[]
  columnHint?: number
  unitary?: Unitary
  preparation?: StateExpr
  removeSpan?: Span
  angle?: string
  angleSpan?: Span
  bit?: string
  query?: { oracle: string; address: string[]; target: string[]; values: readonly number[] }
  readout?: string
  editable: boolean
}
export type ViewMode = 'enumerated' | 'symbolic' | 'aggregated'
export type CircuitPreview = {
  table: readonly number[]
  outputWidth: number
  bindings?: ReadonlyMap<string, Value>
}
export type Program = {
  wires: string[]
  bits: string[]
  operations: Operation[]
  bindings: Map<string, Value>
  mode?: ViewMode
  checks: string[]
  declaredWires: boolean
  proofCircuit?: ProofCircuit
  previewIssue?: string
  concreteBody?: string
}

export const example = `# Bell pair with a relative phase
QReg[2] q

Unitary Entangle = BasisAction {
  |a,b> -> |a,a xor b>
}
Gate BellLink = ToGate(Entangle)
Unitary Hadamard = ToUnitary(H)

State initial = |00>
q = initial

apply H to q[0]
apply BellLink to (q[0], q[1])
apply P(pi/2) to q[1]
`

type Token = Span & { text: string }
type WireReference = { name: Token; index?: number | 'last'; indexToken?: Token }

// A homogeneous H or X tensor lowers to primitive gates in both machine backends.
function repeatedPrimitive(gate: GateExpr): Extract<GateExpr, { kind: 'primitive' }> | undefined {
  if (gate.kind === 'primitive' && ['h', 'x'].includes(gate.unitary.name)) return gate
  if (gate.kind !== 'tensor') return
  const left = repeatedPrimitive(gate.left), right = repeatedPrimitive(gate.right)
  if (left && right && left.unitary.name === right.unitary.name) return left
}
const tokenPattern = /#[^\r\n]*|\/\/[^\r\n]*|\/\*[\s\S]*?\*\/|\s+|\|[^<>⟨⟩|\r\n]*[>⟩]|[<⟨][^<>⟨⟩|\r\n]*\||\d+(?:\.(?!\.)\d*)?(?:[eE][+-]?\d+)?|\.\.|\.\d+(?:[eE][+-]?\d+)?|[A-Za-z_]\w*|>>|->|==|./gu
const ketToken = /^\|.*[>⟩]$/u
const braToken = /^[<⟨].*\|$/u
const isName = /^[A-Za-z_]\w*$/
const viewModes = new Set<string>(['enumerated', 'symbolic', 'aggregated'])
const nonunitary = new Set(['measure', 'reset', 'barrier'])
const infix: Record<string, number> = { '>>': 1, '+': 2, '-': 2, '@': 3, '*': 4, '/': 4, on: 5 }

export class QSpecError extends Error {
  readonly span: Span
  constructor(message: string, span: Span) {
    super(message)
    this.span = span
  }
}

class Parser {
  private source: string
  private index = 0
  private tokens: Token[]
  private program: Program = {
    wires: [], bits: [], operations: [], bindings: new Map(), checks: [], declaredWires: false,
  }
  private registers = new Map<string, string[]>()
  private oracles: Map<string, readonly number[]>
  private preview?: CircuitPreview
  private machine?: CandidateBlock
  private parameter?: string
  private bodyStart?: number
  private concreteEdits: Edit[] = []
  private visualization?: { name: string; token: Token }
  private prepared = new Set<string>()
  private rule?: { size: number; indices: Map<string, number>; rows: (RuleRow | undefined)[]; budget: number }

  constructor(source: string, oracles?: ReadonlyMap<string, readonly number[]>, preview?: CircuitPreview, machine?: CandidateBlock) {
    this.source = source
    this.oracles = new Map(oracles)
    this.preview = preview
    this.machine = machine
    this.program.bindings = new Map(preview?.bindings)
    this.tokens = [...source.matchAll(tokenPattern)]
      .filter(([text]) => !/^\s|^#|^\/\/|^\/\*/.test(text))
      .map(([text], i, list) => ({ text, start: list[i].index, end: list[i].index + text.length }))
  }

  private peek() {
    return this.tokens[this.index] ?? { text: '', start: this.source.length, end: this.source.length }
  }
  private get previous() { return this.tokens[this.index - 1] ?? this.peek() }
  private take() { const token = this.peek(); this.index++; return token }
  private eat(text: string) { return this.peek().text === text ? this.take() : undefined }
  private require(text: string) { return this.eat(text) ?? this.fail(`Expected “${text}”.`) }
  private fail(message: string, token: Span = this.peek()): never { throw new QSpecError(message, token) }
  private name() {
    const token = this.take()
    if (!isName.test(token.text)) this.fail('Expected a name.', token)
    return token
  }
  private integer() {
    const token = this.take()
    if (!/^\d+$/.test(token.text) || !Number.isSafeInteger(Number(token.text))) this.fail('Expected a nonnegative integer.', token)
    return Number(token.text)
  }
  private widthTerm(): Width | undefined {
    if (!this.eat('[')) return undefined
    const dimension = this.peek()
    let width: Width
    if (this.eat('inputWidth') || this.eat('outputWidth')) {
      this.require('(')
      const oracle = this.name()
      this.require(')')
      const table = this.oracles.get(oracle.text)
      if (this.machine) {
        if (oracle.text !== this.parameter) this.fail('Use the circuit oracle to specify a register width.', oracle)
        width = dimension.text === 'inputWidth' ? 'inputWidth' : 'outputWidth'
      } else {
        if (!table) this.fail(`Bind oracle ${oracle.text} to preview its width.`, oracle)
        width = dimension.text === 'inputWidth' ? Math.log2(table.length)
          : this.preview && oracle.text === this.parameter ? this.preview.outputWidth
          : table.reduce((bits, value) => Math.max(bits, Math.ceil(Math.log2(value + 1))), 1)
        this.concreteEdits.push({ start: dimension.start, end: this.previous.end, text: String(width) })
      }
    } else width = this.integer()
    this.require(']')
    if (typeof width === 'number' && (width < 1 || (!this.machine && width > 128))) this.fail('Invalid register width.', this.previous)
    return width
  }

  private width() {
    const width = this.widthTerm()
    if (typeof width === 'string') this.fail('Symbolic widths are supported on machine registers.')
    return width
  }

  parse(previewProblem?: Problem) {
    if (this.preview && (!['circuit', 'quantum'].includes(this.peek().text) || this.tokens[2]?.text !== '('))
      this.fail('Expected a circuit declaration with an oracle parameter.')
    if (this.peek().text === 'circuit' && this.tokens[2]?.text === '{') {
      const reader = new Reader(this.source)
      let circuit: ProofCircuit
      try { circuit = readProofCircuit(reader) }
      catch (error) {
        this.fail(error instanceof Error ? error.message : 'Invalid proof circuit.',
          { start: reader.offset, end: reader.offset + reader.word.length })
      }
      return previewCircuit(circuit, this.source, maxStateQubits, this.oracles, previewProblem)
    }
    while (this.peek().text) {
      if (this.eat(';')) continue
      const first = this.take()
      if (this.machine && first.text !== '}' && (this.machine.readout >= 0 ||
          !['quantum', 'circuit', 'Qubit', 'QReg', 'query', 'apply', 'readout'].includes(first.text)))
        this.fail('The Lean machine supports initialized registers, H, X, XOR queries and one final readout.', first)
      switch (first.text) {
        case 'quantum': case 'circuit': {
          if (this.bodyStart !== undefined || this.program.declaredWires || this.program.operations.length)
            this.fail('Place one circuit declaration after its definitions.', first)
          this.name()
          this.require('(')
          const param = this.name()
          this.parameter = param.text
          if (this.preview) this.oracles.set(param.text, this.preview.table)
          this.require(')')
          this.bodyStart = this.require('{').end
          break
        }
        case '}': {
          if (this.bodyStart === undefined) this.fail('Unexpected closing brace.', first)
          if (this.peek().text) this.fail('Unexpected text after the circuit.')
          let body = this.source.slice(this.bodyStart, first.start)
          for (const edit of this.concreteEdits.filter(e => e.start >= this.bodyStart!).sort((a, b) => b.start - a.start))
            body = body.slice(0, edit.start - this.bodyStart) + edit.text + body.slice(edit.end - this.bodyStart)
          this.program.concreteBody = body
          break
        }
        case 'oracle': {
          const name = this.name()
          this.unique(name)
          this.require('=')
          this.require('[')
          const values = this.list(']', () => this.integer())
          if (values.length < 2 || !Number.isInteger(Math.log2(values.length))) this.fail('An oracle table needs a power-of-two number of entries.', name)
          this.oracles.set(name.text, values)
          break
        }
        case 'query': {
          const name = this.name()
          this.require('(')
          const a = this.wireReference()
          this.require(',')
          const t = this.wireReference()
          this.require(')')
          if (this.machine) {
            if (name.text !== this.parameter || a.name.text === t.name.text)
              this.fail('Query the circuit oracle on two distinct registers.', name)
            this.machine.steps.push({ kind: 'query', address: this.machineRegister(a), target: this.machineRegister(t) })
            break
          }
          const values = this.oracles.get(name.text)
          if (!values) return this.fail(`Unknown oracle ${name.text}.`, name)
          const address = this.resolveWire(a), target = this.resolveWire(t)
          const wires = [...address, ...target]
          if (new Set(wires).size !== wires.length) this.fail('Oracle address and target registers must be disjoint.', name)
          if (2 ** address.length !== values.length)
            this.fail(`Oracle ${name.text} needs ${Math.log2(values.length)} address qubits. The query uses ${address.length}.`, name)
          if (values.some(v => v >= 2 ** target.length))
            this.fail(`The oracle output does not fit the ${target.length}-qubit target register.`, name)
          if (wires.some(w => !this.prepared.has(w))) this.fail('Prepare both oracle registers before querying.', first)
          this.program.operations.push({ start: first.start, ...this.operationEnd(), gate: 'query',
            expression: this.source.slice(first.start, this.previous.end), wires, editable: true,
            query: { oracle: name.text, address, target, values } })
          break
        }
        case 'readout': {
          const start = this.peek().start
          const ref = this.wireReference()
          const register = this.source.slice(start, this.previous.end)
          this.require('as')
          const inferred = this.eat('UInt')
          if (this.machine) {
            const reg = this.machineRegister(ref)
            const width = this.machine.registers[reg].width
            if (!inferred) {
              if (typeof width !== 'number') this.fail('Use UInt for a symbolic readout.')
              this.require(`UInt${width}`)
            }
            this.machine.readout = reg
            break
          }
          const wires = this.resolveWire(ref)
          if (inferred) this.concreteEdits.push({ ...inferred, text: `UInt${wires.length}` })
          else this.require(`UInt${wires.length}`)
          this.requirePrepared(wires, first)
          this.program.operations.push({ start: first.start, ...this.operationEnd(), gate: 'readout',
            expression: this.source.slice(first.start, this.previous.end), readout: register, wires, editable: true })
          break
        }
        case 'Qubit': case 'QReg': case 'Bit': this.register(first); break
        case 'Gate': case 'Unitary': case 'State': case 'Amplitude': case 'Amplitudes': case 'Matrix': case 'BasisAction':
          this.declareBinding(first); break
        case 'apply': case 'measure': case 'reset': case 'barrier': this.operation(first); break
        case 'prep': {
          const start = this.peek().start
          const value = this.expression()
          const expression = this.source.slice(start, this.previous.end)
          this.require('to')
          this.prepare(first, this.operands(), value, expression)
          break
        }
        case 'input': this.fail('Assign the state directly to qubits, for example q = |00>.', first)
        case 'visualize': this.visualize(); break
        case 'assert': this.check(first); break
        case 'prove': this.fail('Use a circuit block to export a Lean claim, or assert for numerical checks.', first)
        default:
          if (first.text === '(' || this.registers.has(first.text)) {
            this.index--
            this.assignment(first, this.operands())
            break
          }
          if (!isName.test(first.text) || this.peek().text !== '=') this.fail('Expected a QSpec declaration or circuit operation.', first)
          this.declareBinding(undefined, first)
      }
    }
    if (this.bodyStart !== undefined && this.program.concreteBody === undefined) this.fail('Expected a closing brace.')
    if (this.visualization && this.program.operations.every(op => op.preparation || op.gate === 'reset' || op.gate === 'barrier')) this.expandVisualization()
    return this.program
  }

  private register(first: Token) {
    const width = this.widthTerm()
    if (first.text !== 'QReg' && width !== undefined) this.fail(`${first.text} is a scalar resource.`, first)
    if (first.text === 'QReg' && width === undefined) this.fail('QReg requires a width, such as QReg[2].', first)
    const name = this.name()
    this.unique(name)
    if (this.machine) {
      if (this.machine.steps.length) this.fail('Initialize machine registers before applying gates.', first)
      if (name.text === this.parameter || this.machine.registers.some(r => r.name === name.text)) this.fail('Expected a fresh register name.', name)
      this.require('=')
      let bits = '0'
      if (!this.eat('zero')) {
        const state = this.expression()
        if (state.type !== 'State' || state.value.kind !== 'ket' || state.value.arity !== (width ?? 1))
          this.fail('Use zero or a basis ket matching a fixed register width.', name)
        bits = state.value.bits
      }
      this.machine.registers.push({ name: name.text, width: width ?? 1, bits, scalar: first.text === 'Qubit' })
      return
    }
    if (typeof width === 'string') this.fail('Bind the oracle to preview this register.', name)
    const entries = width ? Array.from({ length: width }, (_, i) => `${name.text}[${i}]`) : [name.text]
    const destination = first.text === 'Bit' ? this.program.bits : this.program.wires
    if (destination.length + entries.length > 128) this.fail('The workbench supports up to 128 qubits and 128 classical bits.', name)
    destination.push(...entries)
    this.registers.set(name.text, entries)
    if (first.text !== 'Bit') {
      this.program.declaredWires = true
      if (this.peek().text === '=') this.assignment(first, entries, name.end)
    }
  }

  private unique(token: Token) {
    if (this.oracles.has(token.text) || this.registers.has(token.text) || this.program.bindings.has(token.text) || this.isPrimitive(token.text)) {
      this.fail(`“${token.text}” is already defined or is a standard gate.`, token)
    }
  }

  private declareBinding(first?: Token, inferredName?: Token) {
    const width = first ? this.width() : undefined
    const name = inferredName ?? this.name()
    this.unique(name)
    this.require('=')
    let value = this.expression(0, width)
    const expected = first?.text === 'Amplitude' ? 'Scalar' : first?.text
    if (expected === 'Unitary' && value.type === 'Matrix') value = this.matrixOperator(value.value)
    if (expected && value.type !== expected) this.fail(`Expected ${first!.text}, got ${value.type}.`, name)
    if (width !== undefined && this.arity(value) !== width) this.fail(`Expected ${expected}[${width}].`, name)
    if (value.type === 'Unitary') this.validateUnitary(value.value, name)
    if (value.type === 'State') this.validateState(value.value, name)
    this.program.bindings.set(name.text, value)
  }

  private arity(value: Value) {
    if (value.type === 'Matrix') return Math.log2(value.value.length)
    return 'arity' in value.value ? value.value.arity : undefined
  }

  private matrixOperator(values: Matrix): Extract<Value, { type: 'Unitary' }> {
    return { type: 'Unitary', value: { kind: 'matrix', arity: Math.log2(values.length), values } }
  }

  private expression(minimum = 0, width?: number): Value {
    let left = this.atom(width)
    while (this.peek().text) {
      const operator = this.peek()
      const priority = Object.hasOwn(infix, operator.text) ? infix[operator.text] : undefined
      if (priority === undefined || priority < minimum) break
      this.take()
      if (operator.text === 'on') {
        if (left.type !== 'Gate') this.fail('Only a Gate can be placed on wires.', operator)
        const wires = this.eat('[') ? this.list(']', () => this.integer()) : [this.integer()]
        const arity = width ?? Math.max(...wires) + 1
        if (arity > 128 || wires.length !== left.value.arity || new Set(wires).size !== wires.length || wires.some(wire => wire >= arity)) {
          this.fail('The ordered wires must be distinct and match the gate width.', operator)
        }
        left = { type: 'Gate', value: { kind: 'local', arity, inner: left.value, wires } }
      } else left = this.combine(operator, left, this.expression(priority + 1, width))
    }
    return left
  }

  private combine(operator: Token, left: Value, right: Value): Value {
    const op = operator.text
    if (left.type === 'Linear' || right.type === 'Linear') {
      if (left.type === 'Linear' && right.type === 'Linear' && (op === '+' || op === '-')) {
        this.ruleWork(left.value.length + right.value.length)
        const rhs = op === '+' ? right.value : this.scaleTerms(right.value, [-1, 0])
        return { type: 'Linear', value: left.value.concat(rhs) }
      }
      if (left.type === 'Scalar' && right.type === 'Linear' && op === '*') {
        return { type: 'Linear', value: this.scaleTerms(right.value, left.value) }
      }
      if (left.type === 'Linear' && right.type === 'Scalar' && (op === '*' || op === '/')) {
        const factor = op === '*' ? right.value : this.scalar(this.combine(operator, { type: 'Scalar', value: one }, right), operator)
        return { type: 'Linear', value: this.scaleTerms(left.value, factor) }
      }
      this.fail('Amplitude equations must be linear in the input amplitudes.', operator)
    }
    if ((op === '+' || op === '-') && (left.type === 'Matrix' || right.type === 'Matrix') &&
      (left.type === 'Matrix' || left.type === 'Unitary') && (right.type === 'Matrix' || right.type === 'Unitary')) {
      if (this.arity(left) !== this.arity(right)) this.fail('Operator widths must match.', operator)
      const a = left.type === 'Matrix' ? left.value : this.evaluate(() => toMatrix(left.value), operator)
      const b = right.type === 'Matrix' ? right.value : this.evaluate(() => toMatrix(right.value), operator)
      return { type: 'Matrix', value: a.map((row, i) => row.map((entry, j) => add(entry, scale(b[i][j], op === '+' ? 1 : -1)))) }
    }
    if (op === '*' && left.type === 'Scalar' && right.type === 'Matrix') return this.combine(operator, right, left)
    if (left.type === 'Scalar' && right.type === 'Scalar') {
      const a = left.value, b = right.value
      const divisor = magnitude(b) ** 2
      if (op === '+') return { type: 'Scalar', value: add(a, b) }
      if (op === '-') return { type: 'Scalar', value: add(a, scale(b, -1)) }
      if (op === '*') return { type: 'Scalar', value: multiply(a, b) }
      if (op === '/' && divisor > 0) return { type: 'Scalar', value: scale(multiply(a, [b[0], -b[1]]), 1 / divisor) }
    }
    if (left.type === 'State' && right.type === 'State') {
      if (op === '@') return { type: 'State', value: { kind: 'tensor', arity: left.value.arity + right.value.arity, left: left.value, right: right.value } }
      if ((op === '+' || op === '-') && left.value.arity === right.value.arity) {
        const rhs: StateExpr = op === '+' ? right.value : { kind: 'scaled', arity: right.value.arity, factor: [-1, 0], state: right.value }
        return { type: 'State', value: { kind: 'sum', arity: left.value.arity, left: left.value, right: rhs } }
      }
    }
    if (op === '*' && left.type === 'Scalar' && right.type === 'State') {
      return { type: 'State', value: { kind: 'scaled', arity: right.value.arity, factor: left.value, state: right.value } }
    }
    if (right.type === 'Scalar' && ['*', '/'].includes(op) && (left.type === 'State' || left.type === 'Matrix' || left.type === 'Unitary' && left.value.kind === 'matrix')) {
      const [real, imag] = right.value
      const norm = magnitude(right.value) ** 2
      if (op === '/' && !norm) this.fail('Cannot divide by zero.', operator)
      const factor: Complex = op === '*' ? right.value : [real / norm, -imag / norm]
      if (left.type === 'State') return { type: 'State', value: { kind: 'scaled', arity: left.value.arity, state: left.value, factor } }
      if (left.type === 'Matrix') return { type: 'Matrix', value: left.value.map(row => row.map(entry => multiply(entry, factor))) }
      if (left.value.kind === 'matrix') return { type: 'Unitary', value: { ...left.value, values: left.value.values.map(row => row.map(coefficient => multiply(coefficient, factor))) } }
    }
    if (left.type === 'Matrix' && right.type === 'State' && op === '*' && this.arity(left) === right.value.arity) {
      return { type: 'State', value: { kind: 'action', arity: right.value.arity, state: right.value, unitary: this.matrixOperator(left.value).value } }
    }
    if (left.type === 'Unitary' && right.type === 'State' && op === '*' && left.value.arity === right.value.arity) {
      this.validateUnitary(left.value, operator)
      return { type: 'State', value: { kind: 'action', arity: right.value.arity, state: right.value, unitary: left.value } }
    }
    if (left.type === 'Gate' && right.type === 'Gate' && ['>>', '@'].includes(op)) {
      const width = Math.max(left.value.arity, right.value.arity)
      const a = widen(left.value, width), b = widen(right.value, width)
      if (op === '@') return { type: 'Gate', value: { kind: 'tensor', arity: left.value.arity + right.value.arity, left: left.value, right: right.value } }
      if (a.arity === b.arity) return { type: 'Gate', value: { kind: 'sequence', arity: width, left: a, right: b } }
    }
    if (left.type === 'Unitary' && right.type === 'Unitary') {
      if (op === '@') return { type: 'Unitary', value: { kind: 'tensor', arity: left.value.arity + right.value.arity, left: left.value, right: right.value } }
      if (op === '*' && left.value.arity === right.value.arity) {
        return { type: 'Unitary', value: { kind: 'sequence', arity: left.value.arity, left: right.value, right: left.value } }
      }
    }
    return this.fail(`Cannot use “${op}” with ${left.type} and ${right.type} of these widths.`, operator)
  }

  private atom(width?: number): Value {
    const token = this.take()
    const value = token.text
    if (this.rule) {
      this.ruleWork(1)
      const index = this.rule.indices.get(value)
      if (index !== undefined) return { type: 'Scalar', value: [index, 0] }
      if (value === 'in') {
        this.require('[')
        const input = this.ruleIndex()
        const end = this.require(']').end
        return { type: 'Linear', value: [{ input, coefficient: one,
          source: { start: token.start, end, text: this.source.slice(token.start, end) } }] }
      }
      if (value === 'sum') return this.ruleSum()
      if (!['(', '-', '+', 'sqrt', 'exp', 'pi', 'tau', 'euler', 'i'].includes(value) && !/^(?:\d|\.\d)/.test(value)) {
        const binding = this.program.bindings.get(value)
        if (binding?.type === 'Scalar') return binding
        this.fail(`Unknown scalar or index “${value}” in amplitude equation.`, token)
      }
    }
    if (value === '(') {
      const inner = this.expression(0, width)
      this.require(')')
      return inner
    }
    if (value === '-' || value === '+') {
      const operand = this.atom(width)
      if (operand.type === 'Linear') return value === '+' ? operand : { type: 'Linear', value: this.scaleTerms(operand.value, [-1, 0]) }
      if (operand.type === 'Matrix') return value === '+' ? operand : {
        type: 'Matrix', value: operand.value.map(row => row.map(entry => scale(entry, -1))),
      }
      const scalar = this.scalar(operand, token)
      return { type: 'Scalar', value: scale(scalar, value === '-' ? -1 : 1) }
    }
    if (/^(?:\d|\.\d)/.test(value)) {
      const number = Number(value)
      if (!Number.isFinite(number)) this.fail('Expected a finite number.', token)
      return { type: 'Scalar', value: [number, 0] }
    }
    if (ketToken.test(value)) {
      const bits = this.basisBits(this.diracProduct(token, ketToken), token)
      if (braToken.test(this.peek().text)) {
        const bra = this.take()
        const input = this.basisBits(this.diracProduct(bra, braToken), bra)
        if (input.length !== bits.length) this.fail('The ket and bra must have the same width.', bra)
        if (bits.length > maxMatrixQubits) this.fail(`Outer products support up to ${maxMatrixQubits} qubits.`, token)
        const outputRow = parseInt(bits, 2), inputColumn = parseInt(input, 2)
        const size = 2 ** bits.length
        return { type: 'Matrix', value: Array.from({ length: size }, (_, i) =>
          Array.from({ length: size }, (_, j) => i === outputRow && j === inputColumn ? one : zero)) }
      }
      return { type: 'State', value: { kind: 'ket', arity: bits.length, bits } }
    }
    if (value === 'pi' || value === 'tau' || value === 'euler' || value === 'i') {
      return { type: 'Scalar', value: value === 'i' ? [0, 1] : [{ pi: Math.PI, tau: 2 * Math.PI, euler: Math.E }[value], 0] }
    }
    if (value === 'Matrix') return this.matrix()
    if (value === 'AmplitudeRule') return this.amplitudeRule(token, width)
    if (value === 'BasisAction') return { type: 'Unitary', value: this.basisAction(width) }
    if (value === '[') return { type: 'Amplitudes', value: this.list(']', () => this.scalar(this.expression(), this.previous)) }
    if (['ToGate', 'ToUnitary', 'ToMatrix', 'ToBasisAction', 'ToAmplitudes', 'ToState', 'StateFromAmplitudes',
      'AmplitudeOf', 'adjoint', 'control', 'sqrt', 'exp'].includes(value)) {
      return this.call(token, width)
    }
    if (this.isPrimitive(value)) {
      const name = value.toLowerCase()
      const [arity, parameter] = name === 'i' ? [1, 0] : gates[name as keyof typeof gates]
      let angle: number | undefined
      if (parameter) {
        this.require('(')
        const [real, imaginary] = this.scalar(this.expression(), token)
        if (Math.abs(imaginary) > epsilon || !Number.isFinite(real)) this.fail('A rotation angle must be finite and real.', token)
        angle = real
        this.require(')')
      }
      return { type: 'Gate', value: { kind: 'primitive', arity, unitary: { kind: 'primitive', arity, name, angle } } }
    }
    const binding = this.program.bindings.get(value)
    return binding ?? this.fail(`Unknown expression “${value || 'end of input'}”.`, token)
  }

  private isPrimitive(value: string) {
    const gate = value.toLowerCase()
    return value === 'I' || (gate !== 'i' && !nonunitary.has(gate) && Object.hasOwn(gates, gate))
  }

  private call(token: Token, width?: number): Value {
    const name = token.text
    this.require('(')
    const arg = this.expression(0, width)
    if (name === 'AmplitudeOf') {
      this.require(',')
      const ket = this.expression()
      this.require(')')
      if (arg.type !== 'State' || ket.type !== 'State' || ket.value.kind !== 'ket' || ket.value.arity !== arg.value.arity) {
        return this.fail('AmplitudeOf expects a State and a basis ket of the same width.', token)
      }
      const index = parseInt(ket.value.bits, 2)
      return { type: 'Scalar', value: this.evaluate(() => evaluateState(arg.value)[index], token) }
    }
    this.require(')')
    if (arg.type === 'Matrix' && name === 'ToMatrix') return arg
    if (name === 'sqrt' || name === 'exp') {
      const [a, b] = this.scalar(arg, token)
      return { type: 'Scalar', value: name === 'exp' ? scale(phase(b), Math.exp(a))
        : scale(phase(Math.atan2(b, a) / 2), Math.sqrt(Math.hypot(a, b))) }
    }
    if ((name === 'ToGate' && arg.type === 'Unitary') || (arg.type === 'Matrix' && (name === 'ToGate' || name === 'ToUnitary'))) {
      const operator = arg.type === 'Matrix' ? this.matrixOperator(arg.value) : arg
      this.validateUnitary(operator.value, token)
      if (name === 'ToUnitary') return operator
      return { type: 'Gate', value: { kind: 'abstract', arity: operator.value.arity, unitary: operator.value } }
    }
    if (name === 'ToUnitary' && arg.type === 'Gate') {
      return { type: 'Unitary', value: { kind: 'gate-shadow', arity: arg.value.arity, gate: arg.value } }
    }
    if (name === 'ToMatrix' && arg.type === 'Unitary') {
      return { type: 'Matrix', value: this.evaluate(() => toMatrix(arg.value), token) }
    }
    if (name === 'ToBasisAction' && arg.type === 'Unitary') {
      if (arg.value.kind === 'basis') return { type: 'BasisAction', value: arg.value }
      const matrix = this.evaluate(() => toMatrix(arg.value), token)
      const outputs = matrix.map((_, column) => matrix.findIndex(row => magnitude(add(row[column], [-1, 0])) < epsilon))
      if (outputs.some(output => output < 0) || new Set(outputs).size !== outputs.length) {
        this.fail('This unitary is not an unweighted basis permutation.', token)
      }
      return { type: 'BasisAction', value: { kind: 'basis', arity: arg.value.arity, outputs, description: 'Basis permutation of the unitary.' } }
    }
    if (name === 'ToAmplitudes' && arg.type === 'State') {
      return { type: 'Amplitudes', value: this.evaluate(() => evaluateState(arg.value), token) }
    }
    if ((name === 'ToState' || name === 'StateFromAmplitudes') && arg.type === 'Amplitudes') {
      const arity = Math.log2(arg.value.length)
      if (!Number.isInteger(arity) || arity < 1 || arity > maxStateQubits) {
        this.fail(`Expected 2ⁿ amplitudes for 1–${maxStateQubits} qubits.`, token)
      }
      return { type: 'State', value: { kind: 'amplitudes', arity, entries: arg.value } }
    }
    if ((name === 'adjoint' || name === 'control') && (arg.type === 'Gate' || arg.type === 'Unitary')) {
      const arity = arg.value.arity + (name === 'control' ? 1 : 0)
      return arg.type === 'Gate' ? { type: 'Gate', value: { kind: name, arity, inner: arg.value } }
        : { type: 'Unitary', value: { kind: name, arity, inner: arg.value } }
    }
    return this.fail(`${name} cannot use a ${arg.type} in this form.`, token)
  }

  private list<T>(end: string, read: () => T): T[] {
    if (this.eat(end)) return []
    const entries = [read()]
    while (this.eat(',') && this.peek().text !== end) entries.push(read())
    this.require(end)
    return entries
  }

  private matrix(): Value {
    this.require('(')
    this.require('[')
    const values = this.list(']', () => {
      this.require('[')
      return this.list(']', () => this.scalar(this.expression(), this.previous))
    })
    this.require(')')
    const arity = Math.log2(values.length)
    if (!Number.isInteger(arity) || arity < 1 || arity > maxMatrixQubits || values.some(row => row.length !== values.length)) {
      this.fail(`Matrix must be square with 2ⁿ rows for 1–${maxMatrixQubits} qubits.`, this.previous)
    }
    return { type: 'Unitary', value: { kind: 'matrix', arity, values } }
  }

  private ruleWork(cost: number) {
    if ((this.rule!.budget -= cost) < 0) this.fail('AmplitudeRule exceeds the numerical expansion limit.')
  }

  private scaleTerms(terms: RuleTerm[], factor: Complex) {
    this.ruleWork(terms.length)
    return terms.map(term => ({ ...term, coefficient: multiply(term.coefficient, factor) }))
  }

  private ruleInteger() {
    const start = this.peek()
    const [n, im] = this.scalar(this.expression(), start)
    if (im !== 0 || !Number.isSafeInteger(n)) this.fail('Expected an integer index or range bound.', start)
    return n
  }

  private ruleIndex() {
    const token = this.peek()
    const n = this.ruleInteger()
    if (n < 0 || n >= this.rule!.size) this.fail(`Amplitude index ${n} is outside 0..${this.rule!.size - 1}.`, token)
    return n
  }

  // Replay the bounded body with its index in scope. Both loops and sums
  // use ordinary QSpec scalar expressions for their bounds and coefficients.
  private ruleRange(delimiter: string, body: () => void) {
    const name = this.name()
    if (['in', 'out', 'sum', 'for', 'sqrt', 'exp'].includes(name.text)) this.fail('Choose an index name.', name)
    this.require('in')
    const first = this.ruleInteger()
    this.require('..')
    const last = this.ruleInteger()
    if (last < first) this.fail('Expected an ascending inclusive range.', name)
    this.require(delimiter)
    const bodyStart = this.index
    const indices = this.rule!.indices
    const outer = indices.get(name.text)
    for (let i = first; i <= last; i++) {
      this.ruleWork(1)
      indices.set(name.text, i)
      this.index = bodyStart
      body()
    }
    if (outer === undefined) indices.delete(name.text)
    else indices.set(name.text, outer)
  }

  private ruleSum(): Value {
    const token = this.require('(')
    let total: Value | undefined
    this.ruleRange(',', () => {
      const next = this.expression()
      total = total ? this.combine({ ...token, text: '+' }, total, next) : next
    })
    this.require(')')
    return total!
  }

  private ruleBlock() {
    while (!this.eat('}')) {
      if (this.eat(';')) continue
      if (this.eat('for')) {
        this.ruleRange('{', () => this.ruleBlock())
        continue
      }
      const start = this.require('out')
      this.require('[')
      const output = this.ruleIndex()
      this.require(']')
      this.require('=')
      const rhs = this.expression()
      if (rhs.type !== 'Linear') this.fail('An output equation must be a linear expression in in[index].', start)
      if (this.rule!.rows[output]) this.fail(`Duplicate assignment to out[${output}].`, start)
      const end = this.previous.end
      this.rule!.rows[output] = { terms: rhs.value, source: { start: start.start, end, text: this.source.slice(start.start, end) } }
    }
  }

  private amplitudeRule(token: Token, expectedWidth?: number): Value {
    const arity = this.width() ?? expectedWidth
    if (!arity || arity > maxMatrixQubits) this.fail(`Specify an AmplitudeRule width of 1–${maxMatrixQubits} qubits.`, token)
    const size = 2 ** arity
    this.rule = { size, rows: Array(size).fill(undefined), indices: new Map(), budget: 2_000_000 }
    this.require('{')
    this.ruleBlock()
    const rows = this.rule.rows.map((row, i) => row ?? this.fail(`Missing assignment to out[${i}].`, token))
    this.rule = undefined
    const values = rows.map(row => {
      const entries = Array<Complex>(size).fill(zero)
      for (const term of row.terms) entries[term.input] = add(entries[term.input], term.coefficient)
      return entries
    })
    if (!isUnitary(values)) this.fail('The AmplitudeRule must be unitary.', token)
    return { type: 'Unitary', value: { kind: 'amplitude-rule', arity, values, rows } }
  }

  private diracProduct(first: Token, pattern: RegExp, width = Infinity) {
    const terms: string[] = []
    let token = first
    while (true) {
      if (!pattern.test(token.text)) this.fail('Expected a basis literal.', token)
      for (const field of token.text.slice(1, -1).split(',')) {
        const term = field.trim()
        if (/^[01]+$/.test(term)) {
          for (const bit of term) terms.push(bit)
        } else terms.push(term)
      }
      if (terms.length >= width || !pattern.test(this.peek().text)) return terms
      token = this.take()
    }
  }

  private basisBits(terms: string[], token: Token) {
    if (!terms.every(term => term === '0' || term === '1')) this.fail('Expected computational basis bits (0 or 1).', token)
    return terms.join('')
  }

  private basisAction(width?: number): Extract<Unitary, { kind: 'basis' }> {
    this.require('{')
    const first = this.take()
    const names = this.diracProduct(first, ketToken)
    const arity = names.length
    if (width !== undefined && width !== arity) this.fail('All basis kets must have the declared width.', first)
    this.require('->')
    const second = this.take()
    const outputTerms = this.diracProduct(second, ketToken, arity)
    if (names.every(term => term === '0' || term === '1')) {
      if (arity > maxMatrixQubits) this.fail('Explicit basis maps support at most six qubits.', first)
      const outputs = Array<number>(2 ** arity).fill(-1)
      const route = (input: string, output: string) => {
        if (![input, output].every(bits => bits.length === arity && /^[01]+$/.test(bits))) this.fail('All basis kets must have the declared width.', first)
        const index = parseInt(input, 2)
        if (outputs[index] !== -1) this.fail('A basis input appears twice.', first)
        outputs[index] = parseInt(output, 2)
      }
      route(names.join(''), this.basisBits(outputTerms, second))
      this.eat(';')
      while (!this.eat('}')) {
        const input = this.take()
        const bits = this.basisBits(this.diracProduct(input, ketToken), input)
        this.require('->')
        const output = this.take()
        route(bits, this.basisBits(this.diracProduct(output, ketToken, arity), output))
        this.eat(';')
      }
      const destinations = new Set(outputs)
      if (destinations.size !== outputs.length || destinations.has(-1)) this.fail('A basis action must permute all basis kets.', first)
      return { kind: 'basis', arity, outputs, description: 'Permute basis kets using the declared lookup table.' }
    }
    if (arity > 12 || new Set(names).size !== arity || !names.every(name => isName.test(name))) {
      this.fail('Expected 1–12 distinct basis variables of the declared width.', first)
    }
    const terms = outputTerms.map(term => term.split(/\s+xor\s+/i))
    if (terms.length !== arity || terms.some(term => term.some(part => !names.includes(part) && part !== '0' && part !== '1'))) {
      this.fail('Use basis variables, bits, or XOR combinations in the output ket.', second)
    }
    this.eat(';')
    this.require('}')
    const outputs = Array.from({ length: 2 ** arity }, (_, x) => terms.reduce((y, term) => (y << 1) |
      term.reduce((bit, part) => bit ^ (part === '0' || part === '1' ? Number(part) : (x >> (arity - names.indexOf(part) - 1)) & 1), 0), 0))
    if (new Set(outputs).size !== outputs.length) this.fail('A basis action must be reversible.', first)
    return { kind: 'basis', arity, outputs, description: `|${names.join(',')}⟩ → |${outputTerms.join(',')}⟩` }
  }

  private scalar(value: Value, token: Token): Complex {
    if (value.type !== 'Scalar' || !value.value.every(Number.isFinite)) return this.fail('Expected a finite scalar expression.', token)
    return value.value
  }

  private evaluate<T>(action: () => T, token: Span): T {
    try { return action() } catch (error) {
      return this.fail(error instanceof Error ? error.message : String(error), token)
    }
  }

  private validateUnitary(unitary: Unitary, token: Span) {
    if (unitary.kind === 'matrix' && !isUnitary(unitary.values)) this.fail('The matrix must be unitary.', token)
    if (unitary.kind === 'sequence' || unitary.kind === 'tensor') {
      this.validateUnitary(unitary.left, token)
      this.validateUnitary(unitary.right, token)
    }
    if ('inner' in unitary) this.validateUnitary(unitary.inner, token)
  }

  private wireReference(): WireReference {
    const name = this.name()
    if (!this.eat('[')) return { name }
    const indexToken = this.peek()
    const index = this.eat('last') ? 'last' : this.integer()
    this.require(']')
    return { name, index, indexToken }
  }

  private machineRegister(ref: WireReference, indexed = false) {
    const id = this.machine!.registers.findIndex(r => r.name === ref.name.text)
    if (id < 0 || (!indexed && ref.index !== undefined)) this.fail('Expected a declared whole machine register.', ref.name)
    return id
  }

  private resolveWire({name, index: subscript, indexToken}: WireReference) {
    const register = this.registers.get(name.text)
    if (!register || !this.program.wires.includes(register[0])) return this.fail(`Unknown qubit “${name.text}”.`, name)
    if (subscript === undefined) return register
    const index = subscript === 'last' ? register.length - 1 : subscript
    if (subscript === 'last') this.concreteEdits.push({ ...indexToken!, text: String(index) })
    if (index >= register.length || !register[index].includes('[')) return this.fail('Qubit index is outside the register.', name)
    return [register[index]]
  }

  private references() {
    return this.eat('(') ? this.list(')', () => this.wireReference()) : [this.wireReference()]
  }
  private operands() {
    return this.references().flatMap(ref => this.resolveWire(ref))
  }

  private assignment(first: Token, wires: string[], removeStart?: number) {
    this.require('=')
    const start = this.peek().start
    const wrapped = this.eat('ToQubits')
    if (wrapped) this.require('(')
    let value: Value
    if (!this.program.bindings.has('zero') && this.eat('zero')) {
      const bits = '0'.repeat(wires.length)
      value = { type: 'State', value: { kind: 'ket', arity: wires.length, bits } }
      this.concreteEdits.push({ ...this.previous, text: '|' + bits + '>' })
    } else value = this.expression()
    if (wrapped) this.require(')')
    this.prepare(first, wires, value, this.source.slice(start, this.previous.end), removeStart)
  }

  private validateState(state: StateExpr, token: Token) {
    if (state.arity > maxStateQubits) return
    const norm = this.evaluate(() => evaluateState(state).reduce((sum, a) => sum + magnitude(a) ** 2, 0), token)
    if (!(Math.abs(norm - 1) <= epsilon)) this.fail('A State must have unit norm.', token)
  }

  private prepare(first: Token, wires: string[], value: Value, expression: string, removeStart?: number) {
    if (value.type !== 'State') this.fail('Qubit preparation requires a State.', first)
    if (value.value.arity !== wires.length || new Set(wires).size !== wires.length) {
      this.fail(`Choose ${value.value.arity} distinct qubits for this State.`, first)
    }
    this.validateState(value.value, first)
    for (const wire of wires) this.prepared.add(wire)
    const span = this.operationEnd()
    this.program.operations.push({ start: first.start, ...span, gate: 'prep', expression, wires,
      preparation: value.value, editable: true,
      removeSpan: removeStart === undefined ? undefined : { start: removeStart, end: span.end } })
  }

  private requirePrepared(wires: string[], token: Token) {
    const missing = wires.filter(wire => !this.prepared.has(wire))
    if (missing.length) this.fail(`Unprepared qubits: ${missing.join(', ')}. Assign a state or prepare them before use.`, token)
  }

  private operationEnd() {
    const end = this.eat(';')?.end ?? this.previous.end
    const hint = this.source.slice(end).match(/^[ \t]*# @workbench-column (\d{1,4})\b/)
    return { end: end + (hint?.[0].length ?? 0), columnHint: hint ? Number(hint[1]) - 1 : undefined }
  }

  private operation(first: Token) {
    let unitary: Extract<Unitary, { kind: 'gate-shadow' }> | undefined
    let expression = first.text
    let angle: string | undefined
    let angleSpan: Span | undefined
    let each = false
    const editsStart = this.concreteEdits.length
    if (first.text === 'apply') {
      if (this.eat('prep')) {
        if (this.machine) this.fail('Initialize machine registers in their declaration.', first)
        this.require('(')
        const start = this.peek().start
        const state = this.expression()
        const expression = this.source.slice(start, this.previous.end)
        this.require(')')
        this.require('to')
        this.prepare(first, this.operands(), state, expression)
        return
      }
      each = !this.program.bindings.has('each') && !!this.eat('each')
      const start = this.peek().start
      const value = this.expression()
      if (value.type !== 'Gate') return this.fail('apply expects a Gate. Convert a Unitary using ToGate.', first)
      expression = this.source.slice(start, this.previous.end)
      unitary = { kind: 'gate-shadow', arity: value.value.arity, gate: value.value }
      const parameter = /^(?:R[XYZ]|P)\(([\s\S]*)\)$/i.exec(expression)
      if (parameter && value.value.kind === 'primitive') {
        angle = parameter[1]
        angleSpan = { start: start + expression.indexOf('(') + 1, end: this.previous.end - 1 }
      }
      this.require('to')
    } else this.eat(first.text === 'measure' ? 'on' : 'to')
    const refs = this.references()
    const primitive = unitary && repeatedPrimitive(unitary.gate)
    if (this.machine) {
      if (!unitary || !primitive || refs.length !== 1) this.fail('The Lean machine supports H and X on a single register.', first)
      const ref = refs[0], reg = this.machineRegister(ref, true)
      const width = this.machine.registers[reg].width
      if (each ? ref.index !== undefined || unitary.arity !== 1 :
          ref.index === undefined ? width !== unitary.arity : unitary.arity !== 1)
        this.fail('Gate width must match the register. Use apply each for a symbolic tensor power.', first)
      if (ref.index !== undefined && this.machine.registers[reg].scalar) this.fail('Index a QReg, or use the scalar qubit directly.', ref.name)
      if (typeof ref.index === 'number' && typeof width === 'number' && ref.index >= width) this.fail('Qubit index is outside the register.', ref.name)
      this.machine.steps.push({ kind: primitive.unitary.name === 'h' ? 'H' : 'X', reg, each: each || unitary.arity > 1,
        index: typeof ref.index === 'number' ? ref.index : undefined })
      return
    }
    const wires = refs.flatMap(ref => this.resolveWire(ref))
    const tensor = this.parameter && unitary?.gate.kind === 'tensor' && primitive
    if (each || tensor) {
      if (!unitary || unitary.arity !== (each ? 1 : wires.length) || new Set(wires).size !== wires.length)
        this.fail('Choose distinct wires matching the gate width. apply each requires a one-qubit gate.', first)
      this.requirePrepared(wires, first)
      const end = this.previous.end
      const span = this.operationEnd()
      const gateName = tensor ? tensor.unitary.name.toUpperCase() : expression
      const element = tensor || unitary.gate
      const indentation = this.source.slice(0, first.start).match(/(?:^|\n)([ \t]*)$/)?.[1] ?? ''
      this.concreteEdits.splice(editsStart, this.concreteEdits.length - editsStart, {
        start: first.start, end, text: wires.map(w => `apply ${gateName} to ${w}`).join('\n' + indentation),
      })
      for (const wire of wires) this.program.operations.push({ start: first.start, ...span, expression: gateName,
        gate: element.kind === 'primitive' ? element.unitary.name : gateName,
        unitary: { kind: 'gate-shadow', arity: 1, gate: element }, wires: [wire], editable: false })
      return
    }
    let bit: string | undefined
    if (first.text === 'measure' && this.eat('->')) {
      const result = this.name()
      if (!this.program.bits.includes(result.text)) this.fail('Declare a Bit for this measurement result.', result)
      bit = result.text
    }
    if (!wires.length || new Set(wires).size !== wires.length || (unitary ? wires.length !== unitary.arity
      : first.text !== 'barrier' && wires.length !== 1)) this.fail('Choose distinct wires matching the operation width.', first)
    if (first.text === 'reset') this.prepared.add(wires[0])
    else if (first.text !== 'barrier') this.requirePrepared(wires, first)
    this.program.operations.push({ start: first.start, ...this.operationEnd(), expression,
      gate: unitary?.gate.kind === 'primitive' ? unitary.gate.unitary.name
        : expression, unitary, angle, angleSpan, wires, bit, editable: true })
  }

  private visualize() {
    if (this.peek().text !== '{') {
      const token = this.name()
      this.visualization = { name: token.text, token }
    }
    this.require('{')
    while (!this.eat('}')) {
      const field = this.name()
      this.require(':')
      switch (field.text) {
        case 'input': this.fail('Assign the state to qubits before visualize, for example q = |00>.', field)
        case 'basis': this.require('computational'); break
        case 'mode': {
          const mode = this.name()
          if (!viewModes.has(mode.text)) this.fail('Choose enumerated, symbolic, or aggregated mode.', mode)
          this.program.mode = mode.text as ViewMode
          break
        }
        case 'views':
          this.require('[')
          this.list(']', () => {
            const view = this.name()
            if (!['circuit', 'amplitudes', 'interference', 'shadow'].includes(view.text)) this.fail('Unknown visualization.', view)
          })
          break
        default: this.fail('Unknown visualization option.', field)
      }
      this.eat(',')
      this.eat(';')
    }
  }

  private expandVisualization() {
    const { name, token } = this.visualization!
    const gate = this.program.bindings.get(name)
    if (gate?.type !== 'Gate') return this.fail('visualize expects a named Gate.', token)
    if (!this.program.wires.length) this.fail('Declare and prepare qubits for the visualized Gate.', token)
    if (this.program.wires.length !== gate.value.arity) return this.fail('The visualized Gate and register widths differ.', token)
    const emit = (expr: GateExpr, wires: string[]) => {
      if (expr.kind === 'sequence') { emit(expr.left, wires); emit(expr.right, wires); return }
      if (expr.kind === 'tensor') { emit(expr.left, wires.slice(0, expr.left.arity)); emit(expr.right, wires.slice(expr.left.arity)); return }
      if (expr.kind === 'local') { emit(expr.inner, expr.wires.map(wire => wires[wire])); return }
      const unitary = gateShadow(expr)
      this.requirePrepared(wires, token)
      const label = unitary.kind === 'primitive' ? unitary.name : name
      this.program.operations.push({ ...token, gate: label, expression: label, wires, unitary, editable: false })
    }
    emit(gate.value, this.program.wires)
  }

  private check(token: Token) {
    if (this.eat('Equivalent') || this.eat('EquivalentUpToPhase')) {
      const upToPhase = this.previous.text === 'EquivalentUpToPhase'
      this.require('(')
      const left = this.expression()
      this.require(',')
      const right = this.expression()
      this.require(')')
      if (left.type !== 'Gate' || right.type !== 'Gate') return this.fail('Equivalent expects two Gate expressions.', token)
      const [a, b] = this.evaluate(() => [toMatrix(gateShadow(left.value)).flat(), toMatrix(gateShadow(right.value)).flat()], token)
      if (a.length !== b.length) this.fail('Numerical gate equivalence assertion failed: widths differ.', token)
      const reference = b.findIndex(value => magnitude(value) > epsilon)
      const phaseFactor = upToPhase && reference >= 0 ? phase(Math.atan2(a[reference][1], a[reference][0]) - Math.atan2(b[reference][1], b[reference][0])) : one
      if (a.some((value, i) => magnitude(add(value, scale(multiply(b[i], phaseFactor), -1))) > epsilon)) {
        this.fail('Numerical gate equivalence assertion failed.', token)
      }
      this.program.checks.push('Gate equivalence checked numerically.')
      return
    }
    const left = this.scalar(this.expression(), token)
    if (!this.eat('==')) this.require('=')
    const right = this.scalar(this.expression(), token)
    if (magnitude(add(left, scale(right, -1))) > epsilon) this.fail('Numerical amplitude assertion failed.', token)
    this.program.checks.push(`Verified numerically: ${formatComplex(left)} = ${formatComplex(right)}.`)
  }
}

function widen(gate: GateExpr, arity: number): GateExpr {
  if (gate.kind === 'local') return { ...gate, arity }
  if (gate.kind === 'sequence') {
    const left = widen(gate.left, arity), right = widen(gate.right, arity)
    if (left.arity === arity && right.arity === arity) return { ...gate, arity, left, right }
  }
  return gate
}

export const parseQSpec = (source: string, oracles?: ReadonlyMap<string, readonly number[]>, previewProblem?: Problem, preview?: CircuitPreview) =>
  new Parser(source, oracles, preview).parse(previewProblem)
export function parseMachineBlock(declaration: string): CandidateBlock {
  const block: CandidateBlock = { registers: [], steps: [], readout: -1 }
  new Parser(declaration, undefined, undefined, block).parse()
  if (block.readout < 0) throw new Error('End the sampled circuit with one readout.')
  return block
}
export const maxStateQubits = 8

// A tensor product acts on disjoint wire groups. Its factors can be applied
// directly even when the full Kronecker matrix exceeds the dense matrix limit.
function applyStateOperator(state: Complex[], operator: Unitary, wires: number[], width: number): Complex[] {
  if (operator.kind === 'tensor') {
    const split = operator.left.arity
    const left = applyStateOperator(state, operator.left, wires.slice(0, split), width)
    return applyStateOperator(left, operator.right, wires.slice(split), width)
  }
  return applyLocal(state, toMatrix(operator), wires, width)
}

export function evaluateState(state: StateExpr): Complex[] {
  if (state.arity > maxStateQubits) throw new Error(`Numerical state evaluation supports up to ${maxStateQubits} qubits.`)
  switch (state.kind) {
    case 'ket': {
      const index = parseInt(state.bits, 2)
      return Array.from({ length: 2 ** state.arity }, (_, i) => i === index ? one : zero)
    }
    case 'amplitudes': return state.entries
    case 'scaled': return evaluateState(state.state).map(value => multiply(state.factor, value))
    case 'sum': {
      const right = evaluateState(state.right)
      return evaluateState(state.left).map((value, i) => add(value, right[i]))
    }
    case 'tensor': {
      const right = evaluateState(state.right)
      return evaluateState(state.left).flatMap(value => right.map(other => multiply(value, other)))
    }
    case 'action': return applyStateOperator(evaluateState(state.state), state.unitary,
      Array.from({ length: state.arity }, (_, i) => i), state.arity)
  }
}

export function qspecPlacement(source: string, gate: string, wires: string[], column: number, before?: Operation): Edit {
  const key = gate.toLowerCase()
  const expression = Object.hasOwn(gates, key) && gates[key as keyof typeof gates][1] ? `${gate.toUpperCase()}(pi/2)` : gate
  const operands = wires.length === 1 ? wires[0] : `(${wires.join(', ')})`
  const line = nonunitary.has(key) ? `${key} ${operands}` : `apply ${expression} to ${operands}`
  return placeStatement(source, line, column, before)
}

export function placeStatement(source: string, line: string, column: number, before?: Operation): Edit {
  const newline = source.includes('\r\n') ? '\r\n' : '\n'
  const start = before?.start ?? source.length
  const prefix = start && source[start - 1] !== '\n' ? newline : ''
  return { start, end: start, text: `${prefix}${line} # @workbench-column ${column + 1}${newline}` }
}
