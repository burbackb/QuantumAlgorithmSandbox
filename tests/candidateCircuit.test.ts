import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { candidateCircuit } from '../src/candidateCircuit.ts'
import { parseCandidate, checkCandidate, circuitPreview, quantumCircuitSource } from '../src/candidates.ts'
import { parseMachineBlock, parseQSpec } from '../src/qspec.ts'
import { parseProblem } from '../src/problems.ts'

const read = (file: string) => readFileSync(new URL('../examples/simon/' + file, import.meta.url), 'utf8')
const problemFile = 'xor-mask.qproblem', candidateFile = 'fourier-recovery.qcandidate'
const problem = read(problemFile), source = read(candidateFile)

test('either declaration spelling uses QSpec expressions, external oracle dimensions and explicit instance gates', () => {
  for (const header of ['quantum', 'circuit']) {
    const candidate = parseCandidate('Gate Turn = RY(pi/3)\n' + source.replace('circuit', header).replace('each H', 'each Turn'))
    const spec = parseProblem(problem)
    const preview = { ...circuitPreview(candidate, spec, 0), table: [0, 0, 0, 0], outputWidth: 3 }
    const declaration = candidate.kernels.get('FourierRow')!.declaration
    const family = parseQSpec(declaration, undefined, undefined, preview)
    assert.match(family.concreteBody!, /QReg\[3\] label = \|000>/)
    assert.match(family.concreteBody!, /apply Turn to address\[0\]\s+apply Turn to address\[1\]/)
    const flat = parseQSpec('oracle f = [0,0,0,0]\n' + candidate.definitions + family.concreteBody)
    const operations = (p: typeof flat) => p.operations.map(({gate, wires, preparation, unitary, query}) => ({gate, wires, preparation, unitary, query}))
    assert.deepEqual(operations(family), operations(flat))
    assert.ok(!candidate.kernels.get('FourierRow')!.block)
    assert.doesNotMatch(quantumCircuitSource(candidate, spec, 'FourierRow', 3), /inputWidth|outputWidth|apply each/)
  }
})

test('linked source edits survive incomplete syntax, keep the wrapper and refresh after external edits', () => {
  const files = new Map([[candidateFile, source], [problemFile, problem]])
  const doc = candidateCircuit(candidateFile, problemFile, 'FourierRow', 1, k => files.get(k)!, (k, v) => files.set(k, v))
  const declaration = doc.family()
  const instance = doc.concrete()
  assert.match(instance, /QReg\[2\] address/)
  doc.setFamily(declaration.slice(0, -1))
  assert.throws(() => doc.concrete(), /closing brace/)
  const changed = declaration.replace(/apply each H to address\s+readout/, 'readout')
  doc.setFamily(changed)
  assert.equal(files.get(candidateFile), source.replace(declaration, changed))
  assert.equal(checkCandidate(parseProblem(problem), files.get(candidateFile)!).status, 'Fail')
  files.set(candidateFile, '# moved declaration\n' + source)
  files.set(problemFile, problem.replace('preview 2', 'preview 3'))
  assert.equal(doc.family(), declaration)
  assert.match(doc.concrete(), /QReg\[3\] address/)
  assert.equal(doc.preview().table.length, 8)
})

test('indexed machine operations retain symbolic indices and reject invalid fixed indices and widths', () => {
  const family = 'circuit Example(f) { QReg[inputWidth(f)] q = zero apply X to q[0] readout q as UInt }'
  const block = parseMachineBlock(family)
  assert.equal(block.registers[0].width, 'inputWidth')
  assert.deepEqual(block.steps, [{ kind: 'X', reg: 0, each: false, index: 0 }])
  assert.throws(() => parseMachineBlock(family.replace('inputWidth(f)', '2').replace('q[0]', 'q[2]')), /outside/)
  assert.throws(() => parseMachineBlock(family.replace('as UInt', 'as UInt1')), /symbolic readout/)
})
