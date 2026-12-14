export const gates = {
  h: [1, 0], x: [1, 0], y: [1, 0], z: [1, 0],
  s: [1, 0], sdg: [1, 0], t: [1, 0], tdg: [1, 0],
  rx: [1, 1], ry: [1, 1], rz: [1, 1], p: [1, 1],
  cx: [2, 0], cy: [2, 0], cz: [2, 0], swap: [2, 0],
  ccx: [3, 0], reset: [1, 0], measure: [1, 0], barrier: [0, 0],
} as const

export type Gate = keyof typeof gates
export type Span = { start: number; end: number }
export type Operation = Span & {
  gate: Gate
  wires: string[]
  angle?: string
  angleSpan?: Span
  bit?: string
  columnHint?: number
}
export type Circuit = { wires: string[]; bits: string[]; operations: Operation[] }
export type Edit = Span & { text: string }

export const bell = `OPENQASM 3.0;
include "stdgates.inc";

qubit[2] q;
bit[2] c;

// Prepare a Bell pair
h q[0];
cx q[0], q[1];

// Measure both qubits
c[0] = measure q[0];
c[1] = measure q[1];
`

export class QasmError extends Error {
  readonly span: Span

  constructor(message: string, span: Span) {
    super(message)
    this.span = span
  }
}

const angleToken = /\s*(?:\d+(?:\.\d*)?(?:[eE][+-]?\d+)?|\.\d+(?:[eE][+-]?\d+)?|pi\b|tau\b|euler\b|[()+*/-])/y

export function validAngle(source: string) {
  const input = source.trim()
  angleToken.lastIndex = 0
  let expectingValue = true
  let depth = 0
  while (angleToken.lastIndex < input.length) {
    const token = angleToken.exec(input)?.[0].trim()
    if (!token) return false
    if (expectingValue) {
      if (token === '+' || token === '-') continue
      if (token === '(') { depth++; continue }
      if (!/^(?:[\d.]|pi|tau|euler)/.test(token)) return false
      expectingValue = false
    } else if (token === ')') {
      if (--depth < 0) return false
    } else if (/^[+*/-]$/.test(token)) {
      expectingValue = true
    } else {
      return false
    }
  }
  return !expectingValue && depth === 0
}

export function parseQasm(source: string): Circuit {
  // Retain UTF-16 offsets for Monaco diagnostics and precise source edits.
  const code = source.replace(/\/\/[^\r\n]*|\/\*[\s\S]*?\*\//g,
    comment => comment.replace(/[^\r\n]/g, ' '))
  const circuit: Circuit = { wires: [], bits: [], operations: [] }
  const registers = new Set<string>()
  let header = false
  let stdgates = false
  let cursor = 0

  while (cursor < code.length) {
    const start = cursor + (code.slice(cursor).match(/^\s*/)?.[0].length ?? 0)
    if (start === code.length) break
    const semicolon = code.indexOf(';', start)
    const span = { start, end: semicolon < 0 ? code.length : semicolon + 1 }
    const fail = (message: string): never => { throw new QasmError(message, span) }
    if (semicolon < 0) fail('Expected a semicolon to end the statement.')
    cursor = span.end
    const statement = code.slice(start, semicolon).trimEnd()
    const columnMatch = /\/\* @workbench-column (\d{1,5}) \*\/\s*$/.exec(source.slice(start, semicolon))
    const columnHint = columnMatch ? Number(columnMatch[1]) - 1 : undefined

    if (!header) {
      if (!/^OPENQASM\s+3\.0$/.test(statement)) fail('Expected OPENQASM 3.0.')
      header = true
      continue
    }
    if (/^include\s+"stdgates\.inc"$/.test(statement)) {
      stdgates = true
      continue
    }
    const declaration = /^(qubit|bit)\s*(?:\[\s*(\d+)\s*\])?\s+([A-Za-z_]\w*)$/.exec(statement)
    if (declaration) {
      const [, kind, size, name] = declaration
      const count = size ? Number(size) : 1
      const destination = kind === 'qubit' ? circuit.wires : circuit.bits
      if (count < 1 || count + destination.length > 128) fail('The workbench supports up to 128 qubits and 128 bits.')
      if (registers.has(name)) fail(`Register "${name}" is already declared.`)
      const entries = Array.from({ length: count }, (_, i) => size ? `${name}[${i}]` : name)
      registers.add(name)
      destination.push(...entries)
      continue
    }

    const operand = (raw: string, available: string[]) => {
      const ref = /^([A-Za-z_]\w*)(?:\s*\[\s*(\d+)\s*\])?$/.exec(raw.trim())
      const key = ref ? ref[1] + (ref[2] === undefined ? '' : `[${Number(ref[2])}]`) : ''
      if (!available.includes(key)) fail(`Unknown or unsupported operand "${raw.trim()}". Use individual qubits and bits.`)
      return key
    }
    const measurement = /^(.+?)\s*=\s*measure\s+(.+)$/s.exec(statement)
    const arrowMeasurement = /^measure\s+(.+?)\s*->\s*(.+)$/s.exec(statement)
    if (measurement || arrowMeasurement) {
      const [bit, wire] = measurement
        ? [measurement[1], measurement[2]]
        : [arrowMeasurement![2], arrowMeasurement![1]]
      circuit.operations.push({ ...span, gate: 'measure', wires: [operand(wire, circuit.wires)], bit: operand(bit, circuit.bits), columnHint })
      continue
    }

    const call = /^([a-z]\w*)(?:\s*\((.*)\))?(?:\s+(.+))?$/s.exec(statement)
    if (!call || !Object.hasOwn(gates, call[1])) {
      throw new QasmError('This statement is outside the editable OpenQASM subset.', span)
    }
    const [, name, parameter, argumentsText] = call
    const gate = name as Gate
    const [arity, parameters] = gates[gate]
    if (!stdgates && !['measure', 'reset', 'barrier'].includes(gate)) fail('Include "stdgates.inc" to use standard gates.')
    const wires = argumentsText ? argumentsText.split(',').map(raw => operand(raw, circuit.wires)) : []
    if (gate === 'barrier' && !wires.length) wires.push(...circuit.wires)
    if ((gate === 'barrier' ? !wires.length : wires.length !== arity) ||
      new Set(wires).size !== wires.length) fail(`Invalid qubit list for ${gate}.`)
    if (parameters ? parameter === undefined || !validAngle(parameter) : parameter !== undefined) {
      fail(parameters ? 'Expected an angle expression such as pi/2.' : `${gate} takes no angle.`)
    }
    const angleStart = start + statement.indexOf('(') + 1
    circuit.operations.push({
      ...span, gate, wires, columnHint,
      ...(parameter !== undefined ? {
        angle: parameter.trim(),
        angleSpan: { start: angleStart, end: angleStart + parameter.length },
      } : {}),
    })
  }
  if (!header) throw new QasmError('Expected OPENQASM 3.0.', { start: 0, end: 0 })
  return circuit
}

export function insertOperation(source: string, circuit: Circuit, gate: Gate,
  wires: string[], bit?: string, before?: Operation, column?: number): Edit {
  const parameters = gates[gate][1] ? '(pi/2)' : ''
  const hint = column === undefined ? '' : ` /* @workbench-column ${column + 1} */`
  const newline = source.includes('\r\n') ? '\r\n' : '\n'
  const start = before?.start ?? source.length
  const prefix = !before && !source.endsWith('\n') ? newline : ''
  let declaration = ''
  if (gate === 'measure' && !bit) {
    let name = 'result'
    const occupied = new Set([...circuit.wires, ...circuit.bits].map(wire => wire.split('[')[0]))
    while (occupied.has(name)) name += '_'
    bit = name
    declaration = `bit ${name};${newline}`
  }
  const statement = `${bit ? `${bit} = ` : ''}${gate}${parameters} ${wires.join(', ')}${hint};`
  return { start, end: start, text: prefix + declaration + statement + newline }
}

export function layoutCircuit<T extends { wires: string[]; columnHint?: number }>(
  circuit: { wires: string[]; operations: T[] },
) {
  const nextColumn = circuit.wires.map(() => 0)
  let floor = 0
  return circuit.operations.map(operation => {
    const rows = operation.wires.map(wire => circuit.wires.indexOf(wire))
    const min = Math.min(...rows)
    const max = Math.max(...rows)
    const column = Math.max(floor, operation.columnHint ?? 0, ...nextColumn.slice(min, max + 1))
    nextColumn.fill(column + 1, min, max + 1)
    floor = column
    return { operation, rows, min, max, column }
  })
}

export function placeOperation(source: string, circuit: Circuit, gate: Gate, wires: string[], column: number) {
  const before = layoutCircuit(circuit).find(entry => entry.column >= column)?.operation
  const bits = gate === 'measure' ? (before ? parseQasm(source.slice(0, before.start)).bits : circuit.bits) : []
  const bit = bits[circuit.wires.indexOf(wires[0])] ?? bits[0]
  return insertOperation(source, circuit, gate, wires, bit, before, column)
}
