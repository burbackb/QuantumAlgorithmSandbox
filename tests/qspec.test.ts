import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { layoutCircuit } from '../src/qasm.ts'
import { evaluateState, example, parseQSpec, qspecPlacement } from '../src/qspec.ts'
import { buildTrace } from '../src/trace.ts'
import { formatComplex, toMatrix } from '../src/shadow.ts'

test('measurement projects an entangled state and later gates use the sampled branch', () => {
  const p = parseQSpec(`QReg[2] q = (|00> + i * |11>) / sqrt(2)
    Bit result
    measure q[0] -> result
    measure q[1]
    apply X to q[1]
    measure q[1] -> result`)
  for (const value of [0, 1]) {
    const trace = buildTrace(p, layoutCircuit(p), () => value ? .75 : .25)
    const [first, correlated, flipped] = p.operations.filter(op => op.gate === 'measure').map(op => trace.transitions.get(op)!)
    assert.equal(first.readout?.value, value)
    assert.equal(first.readout?.probability, .5)
    assert.deepEqual(first.state?.map(formatComplex), value ? ['0','0','0','1i'] : ['1','0','0','0'])
    assert.deepEqual(correlated.readout, { value, probability: 1 })
    assert.deepEqual(flipped.readout, { value: 1 - value, probability: 1 })
  }
})

test('state-space Shor agrees with the circuit on every amplitude and all four readouts', () => {
  const loadExample = (name: string) => parseQSpec(readFileSync(new URL(`../examples/${name}.qspec`, import.meta.url), 'utf8'))
  const p = loadExample('shor-state-space')
  const original = loadExample('shor-period-finding')
  const spectrum = p.bindings.get('spectrum')
  assert.ok(spectrum?.type === 'State')
  assert.equal(p.checks.length, 3)
  const analytical = evaluateState(spectrum.value)
  for (const program of [original, p]) {
    const layout = layoutCircuit(program)
    for (const frequency of [0, 2, 4, 6]) {
      const samples = [frequency & 4 ? .75 : .25, frequency & 2 ? .75 : .25, .75]
      const trace = buildTrace(program, layout, () => samples.shift()!)
      const fourier = program.operations.filter(op => op.unitary).at(-1)!
      trace.transitions.get(fourier)!.state!.forEach(([re, im], i) =>
        assert.ok(Math.hypot(re - analytical[i][0], im - analytical[i][1]) < 1e-9))
      const results = program.operations.filter(op => op.gate === 'measure').map(op => trace.transitions.get(op)!.readout!)
      assert.equal(results.map(r => r.value).join(''), frequency.toString(2).padStart(3, '0'))
      assert.ok(Math.abs(results.reduce((p, r) => p * r.probability, 1) - .25) < 1e-9)
    }
  }
})

test('full Shor parity split cancels each residue pair and implements the inverse Fourier transform', () => {
  const source = readFileSync(new URL('../examples/shor-cancellations.qspec', import.meta.url), 'utf8')
  const p = parseQSpec(source)
  assert.equal(p.wires.length, 7)
  const split = p.operations.find(op => op.expression === 'SplitByParity')!
  const resolve = p.operations.find(op => op.expression === 'ResolveWithinParity')!
  const trace = buildTrace(p, layoutCircuit(p), () => 0.25)
  const folded = trace.transitions.get(split)!
  for (let s = 0; s < 4; s++) {
    const residue = 2 ** s
    for (const parity of [0, 1]) {
      const index = (2 * s + parity) * 16 + residue
      const terms = folded.terms.filter(term => term.output === index)
      assert.deepEqual(terms.map(term => term.input), [s * 16 + residue, (s + 4) * 16 + residue])
      assert.deepEqual(terms.map(term => formatComplex(term.value)), ['0.25', parity ? '-0.25' : '0.25'])
    }
  }
  const transform = toMatrix({ kind: 'sequence', arity: 3, left: split.unitary!, right: resolve.unitary! })
  for (const [y, row] of transform.entries()) {
    for (const [x, [re, im]] of row.entries()) {
      const angle = -2 * Math.PI * x * y / 8
      assert.ok(Math.hypot(re - Math.cos(angle) / Math.sqrt(8), im - Math.sin(angle) / Math.sqrt(8)) < 1e-9)
    }
  }
  const final = trace.transitions.get(resolve)!.state!
  for (let y = 0; y < 8; y++) {
    const probability = final.slice(y * 16, (y + 1) * 16).reduce((sum, [re, im]) => sum + re * re + im * im, 0)
    assert.ok(Math.abs(probability - (y % 2 ? 0 : 0.25)) < 1e-9)
  }
})

test('amplitude rule contributions keep distinct source terms even when matrix entries cancel', () => {
  const source = `Unitary[1] Pass = AmplitudeRule {
    for s in 0..1 { out[s] = in[s] + in[1-s] - in[1-s] }
  }
  assert Equivalent(ToGate(Pass), I)
  QReg[2] q = (|10> + i * |11>) / sqrt(2)
  apply ToGate(Pass) to q[1]`.replaceAll('\n', '\r\n')
  const p = parseQSpec(source)
  const op = p.operations.at(-1)!
  const step = buildTrace(p, layoutCircuit(p)).transitions.get(op)!
  const terms = step.terms.filter(term => term.output === 2)
  assert.deepEqual(terms.map(t => t.input), [2, 3, 3])
  assert.deepEqual(terms.map(t => formatComplex(t.value)), ['0.7071', '0.7071i', '-0.7071i'])
  assert.deepEqual(terms.map(t => source.slice(t.source!.start, t.source!.end)), ['in[s]', 'in[1-s]', 'in[1-s]'])
  assert.ok(terms[2].source!.start > terms[1].source!.start)
  assert.equal(step.equationFor!(2).text, 'out[s] = in[s] + in[1-s] - in[1-s]')
})

test('finite sums use scoped indices, scalar bindings and inclusive bounds', () => {
  const p = parseQSpec(`Amplitude last = 1
    Unitary Fourier = AmplitudeRule[1] {
      for y in 0..last {
        out[y] = sum(x in 0..last, exp(-i*pi*x*y) * in[x]) / sqrt(2)
      }
    }
    assert Equivalent(ToGate(Fourier), H)
    assert AmplitudeOf(Fourier * |1>, |1>) == -1 / sqrt(2)`)
  assert.equal(p.checks.length, 2)
})

test('amplitude rules diagnose invalid dimensions, indexing, coverage and nonlinear maps', () => {
  const rule = (body: string) => parseQSpec(`Unitary[1] Test = AmplitudeRule { ${body} }`)
  assert.throws(() => rule('out[0] = in[0]'), /Missing assignment to out\[1\]/)
  assert.throws(() => rule('for s in 0..1 { out[0] = in[s] }'), /Duplicate assignment/)
  assert.throws(() => rule('out[2] = in[0]'), /outside 0\.\.1/)
  assert.throws(() => rule('out[0] = in[-1]'), /outside 0\.\.1/)
  assert.throws(() => rule('out[0] = in[0.5]'), /integer index/)
  assert.throws(() => rule('out[0] = in[0]*in[1]'), /must be linear/)
  assert.throws(() => rule('out[0] = 1 + in[0]'), /must be linear/)
  assert.throws(() => rule('out[0] = in[0] / in[1]'), /must be linear/)
  assert.throws(() => rule('for s in 0..1 { out[s] = in[0] }'), /must be unitary/)
  assert.throws(() => rule('for s in 1..0 { out[s] = in[s] }'), /ascending inclusive/)
  assert.throws(() => rule('out[0] = sum(s in 0..0, in[s]) out[1] = in[s]'), /Unknown scalar or index/)
  assert.throws(() => parseQSpec('Unitary[7] Big = AmplitudeRule {}'), /width of 1–6/)
})

test('only prepared operands can be used, in source order', () => {
  const prefix = 'QReg[2] q\nq[1] = |1>\n'
  assert.throws(() => parseQSpec(prefix + 'apply CX to (q[1],q[0])\nq[0] = |0>'), /Unprepared qubits: q\[0\]/)
  assert.throws(() => parseQSpec(prefix + 'measure q[0]'), /Unprepared/)
  assert.doesNotThrow(() => parseQSpec(prefix + 'barrier q\nreset q[0]\napply CX to q'))
  assert.throws(() => parseQSpec('QReg[2] q = |0>'), /2|distinct qubits/)
  assert.throws(() => parseQSpec('Qubit a\n(a,a) = |00>'), /distinct qubits/)
  assert.throws(() => parseQSpec('Qubit a = H'), /requires a State/)
  assert.throws(() => parseQSpec('Qubit a\nGate Mix = H\nvisualize Mix {}'), /Unprepared/)
  assert.throws(() => parseQSpec('Qubit a\ninput = |0>'), /directly to qubits/)
})

test('preparing ordered subsets preserves previous gates and leaves idle wires out of the shadow', () => {
  const program = parseQSpec(`QReg[4] q
    q[1] = ToQubits(|0>)
    apply X to q[1]
    prep (|01> + i * |10>) / sqrt(2) to (q[2], q[0])
    apply Z to q[0]`)
  const trace = buildTrace(program, layoutCircuit(program))
  const at = (i: number) => trace.transitions.get(program.operations[i])!
  assert.deepEqual(at(1).wires, ['q[1]'])
  assert.deepEqual(at(1).state?.map(formatComplex), ['0', '1'])
  assert.deepEqual(at(3).wires, ['q[0]', 'q[1]', 'q[2]'])
  assert.deepEqual(at(3).state?.map(formatComplex), ['0', '0', '0', '0.7071i', '0', '0', '-0.7071', '0'])
})

test('repreparing entangled wires gives a mixed remainder and later preparation recovers a pure state', () => {
  const program = parseQSpec(`QReg[2] pair = ToQubits((|00> + |11>) / sqrt(2))
    reset pair[1]
    apply prep(|1>) to pair[0]
    apply X to pair[1]`)
  const trace = buildTrace(program, layoutCircuit(program))
  assert.match(trace.transitions.get(program.operations[1])!.reason!, /mixed state/)
  assert.deepEqual(trace.transitions.get(program.operations[3])!.state?.map(formatComplex), ['0','0','0','1'])
})

test('replacing a separable target preserves relative phases on other wires', () => {
  const program = parseQSpec(`QReg[2] q = ((|0> + i * |1>) / sqrt(2)) @ |1>
    q[1] = |0>`)
  const trace = buildTrace(program, layoutCircuit(program))
  assert.deepEqual(trace.transitions.get(program.operations[1])!.state?.map(formatComplex), ['0.7071','0','0.7071i','0'])
})

test('derives the circuit and phased Bell amplitudes from one QSpec document', () => {
  const program = parseQSpec(example)
  assert.deepEqual(program.wires, ['q[0]', 'q[1]'])
  assert.deepEqual(program.operations.map(op => op.gate), ['prep', 'h', 'BellLink', 'p'])
  const state = buildTrace(program, layoutCircuit(program)).transitions.get(program.operations.at(-1)!)!.state!
  assert.deepEqual(state.map(formatComplex), ['0.7071', '0', '0', '0.7071i'])
})

test('supports first-class gate, unitary, matrix, state and amplitude expressions', () => {
  const program = parseQSpec(`
Unitary[2] U = BasisAction { |a,b> -> |a,a xor b> }
Gate G = ToGate(U)
Gate C = (H on 0) >> (G on [0,1])
Unitary V = ToUnitary(C)
Matrix M = ToMatrix(V)
BasisAction B = ToBasisAction(ToUnitary(CX))
State psi = |00>
State phi = V * psi
Amplitudes coefficients = ToAmplitudes(phi)
State restored = ToState(coefficients)
Amplitude a = AmplitudeOf(restored, |11>)
assert a = 1 / sqrt(2)
assert Equivalent(G, CX)
QReg[2] q = psi
visualize C { basis: computational, views: [circuit, amplitudes, interference] }
`)
  assert.equal(program.bindings.get('G')?.type, 'Gate')
  assert.equal(program.bindings.get('U')?.type, 'Unitary')
  assert.equal(program.bindings.get('M')?.type, 'Matrix')
  assert.equal(program.checks.length, 2)
  assert.deepEqual(layoutCircuit(program).map(({ column, rows }) => [column, rows]), [[0, [0, 1]], [1, [0]], [2, [0, 1]]])
})

test('handles a complex matrix shadow and local ordered wire embeddings', () => {
  const program = parseQSpec(`
QReg[2] q
Unitary U = Matrix([[1, 1], [1, -1]]) / sqrt(2)
Gate Mix = ToGate(U)
State psi = (|00> + |11>) / sqrt(2)
q = psi
apply Mix to q[1]
apply CX to (q[1], q[0])
`)
  const result = buildTrace(program, layoutCircuit(program)).transitions.get(program.operations.at(-1)!)!.state!
  assert.deepEqual(result.map(formatComplex), ['0.5', '-0.5', '0.5', '0.5'])
})

test('checks types, unitary matrices, reversible maps and normalized preparations', () => {
  assert.throws(() => parseQSpec('Unitary U = H'), /Expected Unitary, got Gate/)
  assert.throws(() => parseQSpec('Unitary U = Matrix([[1, 1], [0, 0]])'), /must be unitary/)
  assert.throws(() => parseQSpec('Unitary U = BasisAction { |a,b> -> |a,a> }'), /must be reversible/)
  assert.throws(() => parseQSpec('QReg[1] q\nq = |0> + |1>'), /must have unit norm/)
  assert.throws(() => parseQSpec('Qubit q\napply ToUnitary(H) to q'), /apply expects a Gate/)
})

test('QSpec placements keep step, operand order, comments, and removable source spans', () => {
  const first = parseQSpec(example).operations[1]
  const edit = qspecPlacement(example, 'CX', ['q[1]', 'q[0]'], 0, first)
  const source = example.slice(0, edit.start) + edit.text + example.slice(edit.end)
  const inserted = parseQSpec(source).operations[1]
  assert.equal(inserted.columnHint, 0)
  assert.deepEqual(inserted.wires, ['q[1]', 'q[0]'])
  assert.match(source.slice(inserted.start, inserted.end), /# @workbench-column 1$/)
  assert.equal(source.slice(0, inserted.start) + source.slice(inserted.end + 1), example)
})

test('factorized kets preserve wire order in basis rules, states and amplitude lookups', () => {
  const program = parseQSpec(`
Unitary Flip = BasisAction { |a>|b> -> |a>|a xor b> }
assert Equivalent(ToGate(Flip), CX)
Unitary Table = BasisAction {
  |0>|0> -> |0,0>  |01> -> |0>|1>
  |1,0> -> |1>|1>  |1>|1> -> |10>
}
assert Equivalent(ToGate(Table), CX)
State psi = (|0⟩|1⟩ + i * |1,0>) / sqrt(2)
assert AmplitudeOf(psi, |0,1>) == 1 / sqrt(2)
assert AmplitudeOf(psi, |1>|0>) == i / sqrt(2)
`)
  assert.equal(program.checks.length, 4)
})

test('outer products map the input column to the output row and form validated gates', () => {
  const program = parseQSpec(`
U = |00><01|
Matrix[2] copy = U
assert AmplitudeOf(U * |01>, |00>) == 1
assert AmplitudeOf(U * |00>, |01>) == 0
Matrix reverse = |0>|1⟩⟨0|<0|
Unitary exchange = U + reverse + |10><1,0| + |11><11|
assert AmplitudeOf(exchange * |00>, |01>) == 1
assert Equivalent(ToGate(-i * |0><1| + i * |1><0|), Y)
`)
  assert.equal(program.bindings.get('U')?.type, 'Matrix')
  assert.equal(program.checks.length, 4)
  assert.throws(() => parseQSpec('Unitary U = |00><01|'), /must be unitary/)
  assert.throws(() => parseQSpec('Gate G = ToGate(|00><01|)'), /must be unitary/)
  assert.throws(() => parseQSpec('U = |00><1|'), /same width/)
  assert.throws(() => parseQSpec('U = |0><q|'), /basis bits/)
  assert.throws(() => parseQSpec('U = |0><0| + |00><00|'), /widths must match/)
  assert.throws(() => parseQSpec('U = |0000000><0000000|'), /up to 6 qubits/)
})

test('the openable Grover circuit marks 11 and amplifies it in one iteration', () => {
  const source = readFileSync(new URL('../examples/grover.qspec', import.meta.url), 'utf8')
  const program = parseQSpec(source)
  assert.equal(program.checks.length, 1)
  const trace = buildTrace(program, layoutCircuit(program))
  const steps = program.operations.filter(op => op.unitary).map(op => trace.transitions.get(op)!.state!.map(formatComplex))
  assert.deepEqual(steps, [
    ['0.5', '0.5', '0.5', '0.5'],
    ['0.5', '0.5', '0.5', '-0.5'],
    ['0', '0', '0', '1'],
  ])
})

test('Shor example computes modular powers, applies the inverse Fourier transform and measures the count register', () => {
  const source = readFileSync(new URL('../examples/shor-period-finding.qspec', import.meta.url), 'utf8')
  const program = parseQSpec(source)
  assert.equal(program.mode, 'enumerated')
  const steps = layoutCircuit(program)
  const transform = steps.findIndex(({ operation }) => operation.expression === 'IQFT')
  assert.ok(transform >= 0)
  const trace = buildTrace(program, steps)
  let state = trace.transitions.get(steps[transform - 1].operation)!.state!
  for (const [index, [real, imaginary]] of state.entries()) {
    const exponent = Math.floor(index / 16), residue = index % 16
    const expected = residue === 2 ** exponent % 15 ? 1 / Math.sqrt(8) : 0
    assert.ok(Math.hypot(real - expected, imaginary) < 1e-9)
  }

  const { operation } = steps[transform]
  const inverseFourier = toMatrix(operation.unitary!)
  for (const [y, row] of inverseFourier.entries()) {
    for (const [x, [real, imaginary]] of row.entries()) {
      const angle = -2 * Math.PI * x * y / 8
      assert.ok(Math.hypot(real - Math.cos(angle) / Math.sqrt(8), imaginary - Math.sin(angle) / Math.sqrt(8)) < 1e-9)
    }
  }
  state = trace.transitions.get(operation)!.state!
  const probabilities = Array<number>(8).fill(0)
  for (const [index, [real, imaginary]] of state.entries()) {
    probabilities[Math.floor(index / 16)] += real ** 2 + imaginary ** 2
  }
  probabilities.forEach((p, y) => assert.ok(Math.abs(p - (y % 2 === 0 ? 0.25 : 0)) < 1e-9))
  assert.deepEqual(steps.slice(transform + 1).map(({ operation }) => [operation.gate, operation.wires, operation.bit]), [
    ['measure', ['count[0]'], 'high'],
    ['measure', ['count[1]'], 'middle'],
    ['measure', ['count[2]'], 'low'],
  ])
})
