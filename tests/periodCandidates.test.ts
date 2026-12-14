import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { checkCandidate, parseCandidate, parsePeriodProblem, quantumCircuitSource } from '../src/periodCandidates.ts'
import { parseQSpec } from '../src/qspec.ts'
import { layoutCircuit } from '../src/qasm.ts'
import { buildTrace } from '../src/trace.ts'

const source = (name: string) => readFileSync(new URL('../examples/shor-period8/' + name, import.meta.url), 'utf8')
const specification = source('period8.qproblem')
const problem = parsePeriodProblem(specification)
const fourier = source('fourier.qcandidate')
const hadamard = source('hadamard.qcandidate')

test('standalone circuit files reproduce the checker distributions for every reachable quantum block', () => {
  const multi = readFileSync(new URL('../examples/period8-design-trial/03-balanced-residue.qcandidate', import.meta.url), 'utf8')
  for (const text of [fourier, hadamard, multi]) {
    const candidate = parseCandidate(text)
    for (const row of checkCandidate(problem, text).rows) {
      for (const [kernel, expected] of Object.entries(row.samples)) {
        const generated = quantumCircuitSource(candidate, problem, kernel, row.period)
        const program = parseQSpec(generated)
        const readout = program.operations.at(-1)!
        const before = program.operations.at(-2)!
        const trace = buildTrace(program, layoutCircuit(program), () => 0.5)
        const { state, wires } = trace.transitions.get(before)!
        const actual = expected.map(() => 0)
        state!.forEach(([re, im], i) => {
          const y = readout.wires.reduce((v, w) => (v << 1) | ((i >> (wires.length - 1 - wires.indexOf(w))) & 1), 0)
          actual[y] += re * re + im * im
        })
        actual.forEach((p, i) => assert.ok(Math.abs(p - expected[i]) < 1e-10, `${kernel}, r=${row.period}, outcome ${i}`))
        const shot = trace.transitions.get(readout)!.readout!
        assert.ok(shot.probability > 0 && Math.abs(shot.probability - expected[shot.value]) < 1e-10)
      }
    }
  }
})

test('oracle tables XOR into an occupied target and UInt readout reports the whole register', () => {
  const text = `oracle f = [0, 2]
    QReg[2] target = |01>
    Qubit address = |1>
    query f(address, target)
    readout target as UInt2`
  const program = parseQSpec(text)
  const trace = buildTrace(program, layoutCircuit(program))
  assert.deepEqual(trace.transitions.get(program.operations.at(-1)!)?.readout, { value: 3, probability: 1 })
  assert.throws(() => parseQSpec(text.replace('[0, 2]', '[0, 4]')), /input and output/)
  assert.throws(() => parseQSpec(text.replace('UInt2', 'UInt1')), /UInt2/)
})

test('the three adaptive design trials reproduce the predicted success probabilities', () => {
  const trials = [
    { file: '01-even-only', verdict: 'Fail', success: [1, 0, 1/2, 1/2], calls: 1 },
    { file: '02-adaptive-contrasts', verdict: 'Fail', success: [1, 1/2, 3/4, 3/4], calls: 2 },
    { file: '03-balanced-residue', verdict: 'Pass', success: [2/3, 2/3, 3/4, 23/32], calls: 2 },
  ]
  for (const trial of trials) {
    const url = new URL(`../examples/period8-design-trial/${trial.file}.qcandidate`, import.meta.url)
    const { status, rows } = checkCandidate(problem, readFileSync(url, 'utf8'))
    assert.equal(status, trial.verdict)
    rows.forEach((row, i) => {
      assert.ok(row.invariant)
      assert.equal(row.calls, trial.calls)
      assert.ok(Math.abs(row.success - trial.success[i]) < 1e-10, `${trial.file}, r=${row.period}`)
    })
  }
})

test('both period candidates meet the per-instance success and query bounds', () => {
  for (const text of [fourier, hadamard]) {
    const { rows, status } = checkCandidate(problem, text)
    assert.equal(status, 'Pass')
    assert.deepEqual(rows.map(r => r.period), [1, 2, 4, 8])
    for (const r of rows) {
      assert.equal(r.calls, 2)
      assert.equal(r.invariant, true)
      assert.ok(Math.abs(r.success - (r.period === 1 ? 1 : 0.75)) < 1e-10)
    }
    const distribution = Object.values(rows[2].samples)[0]
    assert.deepEqual(distribution.flatMap((p, i) => p > 1e-10 ? [i] : []),
      text === fourier ? [0, 2, 4, 6] : [0, 1, 2, 3])
  }
})

test('quantum, classical and contract edits independently affect the verdict', () => {
  assert.equal(checkCandidate(problem, fourier.replace('apply ToGate(InverseFourier8) to count', '')).status, 'Fail')
  const changed = checkCandidate(problem, fourier.replace('lcm(denominator(y1), denominator(y2))', '4'))
  assert.deepEqual(changed.rows.map(r => r.status), ['Fail', 'Fail', 'Pass', 'Fail'])
  assert.equal(checkCandidate(parsePeriodProblem(specification.replace('<= 2', '<= 1')), fourier).status, 'Fail')
  assert.equal(checkCandidate(parsePeriodProblem(specification.replace('2/3', '4/5')), hadamard).status, 'Fail')
  assert.equal(parsePeriodProblem(specification.replace('2/3', '0.75')).threshold, 0.75)
})

test('reading the oracle labels limits coverage to the simulated instance', () => {
  const readWork = hadamard.replace('readout count as UInt3', 'readout work as UInt4')
  const report = checkCandidate(parsePeriodProblem(specification.replace('2/3', '0')), readWork)
  assert.equal(report.status, 'Inconclusive')
  assert.ok(report.rows.every(r => !r.invariant))
  assert.deepEqual(report.rows[2].samples.HadamardSample.map(p => Number(p.toFixed(2))),
    [0.25, 0.25, 0.25, 0.25, ...Array(12).fill(0)])
})

test('conditional samples count calls on each reachable execution path', () => {
  const adaptive = hadamard.replace('z2 = sample HadamardSample(f)', 'if z1 == 0 { return 1 } z2 = sample HadamardSample(f)')
  const report = checkCandidate(parsePeriodProblem(specification.replace('<= 2', '<= 1')), adaptive)
  assert.deepEqual(report.rows.map(r => r.calls), [1, 2, 2, 2])
  assert.deepEqual(report.rows.map(r => r.status), ['Pass', 'Fail', 'Fail', 'Fail'])
})

test('invalid promise, unmatched problem, missing preparation and missing return produce diagnostics', () => {
  const legacy = specification.replace(' up to relabeling', '').replace('f(x) = x mod r', 'such that class(x) = x mod r')
  assert.deepEqual(parsePeriodProblem(legacy).tables, problem.tables)
  const quantified = legacy.replace('class(x) = x mod r', 'for all x, y in 0..7: f(x) == f(y) iff x mod r == y mod r')
  assert.deepEqual(parsePeriodProblem(quantified).tables, problem.tables)
  assert.throws(() => parsePeriodProblem(quantified.replace('iff', 'or')), /iff/)
  assert.throws(() => checkCandidate(problem, hadamard.replace('for Period8', 'for Other')), /Period8/)
  assert.throws(() => checkCandidate(problem, hadamard.replace(' = |0000>', '')), /Prepare both/)
  assert.throws(() => checkCandidate(problem, hadamard.replace('return 1', 'answer = 1')), /return an answer/)
})
