import assert from 'node:assert/strict'
import { test } from 'node:test'
import { bell, insertOperation, layoutCircuit, parseQasm, placeOperation, QasmError, validAngle } from '../src/qasm.ts'

test('parses Bell state controls, targets, and measurement destinations', () => {
  const circuit = parseQasm(bell)
  assert.deepEqual(circuit.wires, ['q[0]', 'q[1]'])
  assert.deepEqual(circuit.operations.map(({ gate }) => gate), ['h', 'cx', 'measure', 'measure'])
  assert.deepEqual(circuit.operations[1].wires, ['q[0]', 'q[1]'])
  assert.equal(circuit.operations[3].bit, 'c[1]')
})

test('inserts a source edit without rewriting adjacent statements or comments', () => {
  const circuit = parseQasm(bell)
  const before = circuit.operations[0]
  const edit = insertOperation(bell, circuit, 'rz', ['q[1]'], undefined, before)
  const updated = bell.slice(0, edit.start) + edit.text + bell.slice(edit.end)
  assert.equal(updated, bell.replace('h q[0];', 'rz(pi/2) q[1];\nh q[0];'))
  assert.equal(parseQasm(updated).operations[0].angle, 'pi/2')
})

test('keeps source spans usable with comments and CRLF', () => {
  const source = bell.replace('h q[0];', 'rx((pi + 2) / 3) /* comment */ q[0];').replaceAll('\n', '\r\n')
  const [operation] = parseQasm(source).operations
  assert.equal(source.slice(operation.start, operation.end), 'rx((pi + 2) / 3) /* comment */ q[0];')
  assert.equal(source.slice(operation.angleSpan!.start, operation.angleSpan!.end), '(pi + 2) / 3')
})

test('rejects incomplete and unsupported code with diagnostic locations', () => {
  assert.throws(() => parseQasm(bell + 'x q[0]'), (error: unknown) =>
    error instanceof QasmError && error.span.start === bell.length)
  assert.throws(() => parseQasm(bell + 'cx q[0], q[0];'), /Invalid qubit/)
  assert.throws(() => parseQasm(bell + 'if (c[0]) { x q[0]; }'), /outside the editable/)
  assert.equal(validAngle('pi /'), false)
  assert.equal(validAngle('-(tau / 2) + 1e-3'), true)
})

test('places a gate in the selected occupied step and shifts the existing gate', () => {
  const edit = placeOperation(bell, parseQasm(bell), 'x', ['q[0]'], 0)
  const updated = bell.slice(0, edit.start) + edit.text + bell.slice(edit.end)
  const layout = layoutCircuit(parseQasm(updated))
  assert.deepEqual(layout.slice(0, 3).map(({ column, operation }) => [column, operation.gate]),
    [[0, 'x'], [1, 'h'], [2, 'cx']])
})

test('keeps a multi-qubit gate in the selected later step across source parsing', () => {
  const edit = placeOperation(bell, parseQasm(bell), 'cx', ['q[1]', 'q[0]'], 4)
  const updated = bell.slice(0, edit.start) + edit.text + bell.slice(edit.end)
  const entry = layoutCircuit(parseQasm(updated)).at(-1)
  assert.equal(entry?.column, 4)
  assert.deepEqual(entry?.operation.wires, ['q[1]', 'q[0]'])
})
