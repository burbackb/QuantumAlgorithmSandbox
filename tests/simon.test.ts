import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { checkCandidate, eliminate, parseCandidate } from '../src/candidates.ts'
import { exportCandidateLean } from '../src/candidateLean.ts'
import { parseProblem, readProblemSpec } from '../src/problems.ts'
import { checkLean } from '../scripts/run-lean.mjs'

const read = (path: string) => readFileSync(new URL('../' + path, import.meta.url), 'utf8')
const problem = read('examples/simon/xor-mask.qproblem')
const candidate = read('examples/simon/fourier-recovery.qcandidate')
const proof = read('examples/simon/fourier-recovery.lean')
const machine = read('lean/CandidateMachine.lean')
const missingLayer = candidate.replace(/apply each H to address\s+readout/, 'readout')

test('Simon previews recover every mask, including the injective case', () => {
  for (const n of [1, 2, 3]) {
    const spec = parseProblem(problem.replace('preview 2', 'preview ' + n))
    const { rows } = checkCandidate(spec, candidate)
    assert.equal(rows.length, 2**n)
    for (const row of rows) {
      assert.equal(row.calls, n+2)
      assert.ok(row.success >= 0.75 - 1e-10)
      assert.ok(row.invariant)
      const expectedProbability = (row.instance === 0 ? 1 : 2) / 2**n
      row.samples.FourierRow.forEach((p, y) => {
        const odd = (y & row.instance).toString(2).replaceAll('0', '').length % 2
        assert.ok(Math.abs(p - (odd ? 0 : expectedProbability)) < 1e-10)
      })
    }
  }
  assert.equal(checkCandidate(parseProblem(problem), missingLayer).status, 'Fail')
})

test('batch sampling permits an empty matrix and enforces scalar and matrix types', () => {
  const empty = candidate.replace('inputWidth(f) + 2', '0')
  for (const r of checkCandidate(parseProblem(problem), empty).rows) {
    assert.equal(r.calls, 0)
    assert.equal(r.success, r.instance === 1 ? 1 : 0)
  }
  const bad = candidate.replace('mask = kernelVector(rows)', 'rows = 0 mask = kernelVector(rows)')
  assert.throws(() => checkCandidate(parseProblem(problem), bad), /matrix/)
  assert.throws(() => exportCandidateLean(readProblemSpec(problem), parseCandidate(bad), machine), /matrix/)
  assert.throws(() => parseCandidate(candidate.replace('count inputWidth(f) + 2', 'count secret')), /Sample counts/)
})

test('binary elimination handles free columns, full rank, and wide pivots', () => {
  assert.equal(eliminate(2, [3]).answer, 3)
  assert.equal(eliminate(2, [3, 2]).answer, 0)
  assert.equal(eliminate(41, [2**40 + 1, ...Array.from({length: 39}, (_, i) => 2**(i+1))]).answer, 2**40 + 1)
  assert.ok(eliminate(3, [0, 0]).steps < eliminate(3, [1, 2]).steps)
})

test('Lean checks the all-size Simon contract and rejects a circuit missing the final Hadamards', {skip: !process.env.LEAN}, async () => {
  const generate = (p: string, c: string) => exportCandidateLean(readProblemSpec(p), parseCandidate(c), machine, proof)
  const theorem = 'QProblem_Simon.Candidate_FourierRecovery.checked'
  const source = generate(problem, candidate)
  assert.equal(source, generate(problem.replace('preview 2', 'preview 80'), candidate))
  await checkLean(source, theorem)
  await assert.rejects(checkLean(generate(problem, missingLayer), theorem), /error:/)
})
