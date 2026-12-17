import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { checkCandidate, parseCandidate } from '../src/candidates.ts'
import { exportCandidateLean } from '../src/candidateLean.ts'
import { parseProblem, readProblemSpec } from '../src/problems.ts'
import { checkLean } from '../scripts/run-lean.mjs'

const read = (file: string) => readFileSync(new URL('../' + file, import.meta.url), 'utf8')
const machine = read('lean/CandidateMachine.lean')
const example = (file: string) => read('examples/oracle-sampling/' + file)
const problem = example('hidden-label.qproblem')
const candidate = example('two-probes.qcandidate')
const proof = example('two-probes.lean')
const generate = (p: string, c: string, script?: string) =>
  exportCandidateLean(readProblemSpec(p), parseCandidate(c), machine, script)

test('symbolic register widths specialize in preview and survive unchanged in the pair theorem', () => {
  assert.equal(generate(problem, candidate), generate(problem.replace('preview 3', 'preview 40'), candidate))
  for (const n of [1, 2, 3, 4]) {
    const { rows } = checkCandidate(parseProblem(problem.replace('preview 3', 'preview ' + n)), candidate)
    for (const row of rows) {
      assert.ok(Math.abs(row.success - (row.instance === 0 ? 1 : 0.75)) < 1e-10)
      assert.equal(row.calls, 2)
      assert.equal(row.time, 9*n + 11)
      assert.equal(row.space, 4*n)
      assert.equal(row.status, 'Inconclusive')
    }
  }
  assert.throws(() => generate(problem, candidate.replace('apply H', 'apply Z')), /cannot be translated/)
})

test('time and space distinguish candidates with identical outputs and query counts', () => {
  const spec = problem.replace('calls to box <= 2', '').replace('O(n)', '4*n')
  const check = (p: string, c = candidate) => checkCandidate(parseProblem(p), c)
  assert.equal(check(spec).status, 'Pass')
  const extraGates = candidate.replace('apply H', 'apply X to address[last] apply X to address[last] apply H')
  const slower = check(spec, extraGates)
  assert.equal(slower.status, 'Fail')
  for (const row of slower.rows) {
    assert.equal(row.calls, 2)
    assert.equal(row.time, 42)
    assert.equal(row.space, 12)
  }
  assert.equal(check(spec.replace('4*n', '4*n - 1')).status, 'Fail')
  assert.match(generate(spec, candidate), /requiredSuccess none/)
  assert.throws(() => readProblemSpec(spec.replace('space <= 4*n', 'space <= 4*n space <= 4*n')), /Duplicate space/)
  assert.throws(() => readProblemSpec(spec.replace('space <= 4*n', 'space <= k')), /k/)
})

test('exact fixed-size resources track live classical buffers and reassignment', () => {
  const spec = 'problem Storage { given oracle g : 0..1 -> 0..1 hidden k in {0} g(x) = k success >= 1 time <= 100 space <= 3 }'
  const candidate = 'candidate Reset(g) { x = 1 x = 2 return 0 }'
  const result = checkCandidate(parseProblem(spec), candidate)
  assert.equal(result.status, 'Pass')
  assert.equal(result.rows[0].time, 7)
  assert.equal(result.rows[0].space, 3)
  assert.equal(checkCandidate(parseProblem(spec), candidate.replace('x = 2', 'y = 2')).status, 'Fail')
  assert.throws(() => readProblemSpec(spec.replace('100', 'O(1)')), /size parameter/)
})

test('Lean proves all-width period resources independently of success and rejects an impossible time bound', { skip: !process.env.LEAN }, async () => {
  const spec = read('examples/families/shor-period.qproblem')
  const program = parseCandidate(read('examples/families/hadamard-period.qcandidate'))
  const script = read('examples/families/hadamard-period.lean')
  const source = (p: string) => exportCandidateLean(readProblemSpec(p), program, machine, script, true)
  const theorem = 'QProblem_CyclicPeriod.Candidate_HadamardRange.checkedResources'
  await checkLean(source(spec), theorem)
  await assert.rejects(checkLean(source(spec.replace('time <= O(n)', 'time <= O(0)')), theorem), /unsolved goals|omega/)
})

test('multivariate complexity uses one uniform constant and both symbolic sizes', () => {
  const p = problem.replace('size n preview 3', 'size n preview 3 size m preview 4')
    .replace('space <= O(n)', 'space <= O(n + m)')
  const lean = generate(p, candidate)
  assert.match(lean, /∃ factor cutoff : Nat, 0 < factor ∧\s+∀ \(p_n : Nat\) \(p_m : Nat\)/)
  assert.match(lean, /cutoff ≤ p_n \+ p_m → space ≤ factor \* \(spaceBound p_n p_m\)/)
  assert.equal(lean, generate(p.replace('preview 4', 'preview 400'), candidate))
})

test('width-independent Hadamard period sampling reproduces the finite preview at several sizes', () => {
  const spec = read('examples/families/shor-period.qproblem')
  const algorithm = read('examples/families/hadamard-period.qcandidate')
  assert.match(generate(spec, algorithm), /def Solves/)
  for (const n of [1, 2, 3, 4]) {
    for (const row of checkCandidate(parseProblem(spec.replace('preview 3', 'preview ' + n)), algorithm).rows) {
      assert.ok(Math.abs(row.success - (row.instance === 1 ? 1 : 0.75)) < 1e-10)
      assert.equal(row.calls, 2)
    }
  }
})

test('Lean checks a generic pair and rejects weakened success, budget violations and unfinished proofs', { skip: !process.env.LEAN }, async () => {
  const theorem = 'QProblem_HiddenLabel.Candidate_TwoProbes.checked'
  await checkLean(generate(problem, candidate, proof), theorem)
  for (const [p, c] of [[problem, candidate.replace('return second', 'return first')], [problem.replace('<= 2', '<= 1'), candidate]]) {
    await assert.rejects(checkLean(generate(p, c, proof), theorem), /unsolved goals|is false/)
  }
  await assert.rejects(checkLean(generate(problem, candidate, 'theorem verified : Solves := by sorry'), theorem), /incomplete proof/)
})

test('Lean computes the exact one- and two-sample period success at n = 1, r = 2', { skip: !process.env.LEAN }, async () => {
  const spec = read('examples/families/shor-period.qproblem')
  const two = read('examples/families/hadamard-period.qcandidate')
  const one = two.replace('b = sample HadamardSample(f)', '').replace('max(a, b)', 'a')
  for (const [program, num, den] of [[two, 3, 4], [one, 1, 2]] as const) {
    const definitions = generate(spec, program).split('\ntheorem verified :')[0]
    const theorem = 'QProblem_CyclicPeriod.Candidate_HadamardRange.instanceSuccess'
    await checkLean(definitions + `
theorem sampleLaw : block_HadamardSample 1 id =
    [⟨0,1,1,4⟩, ⟨1,1,1,4⟩, ⟨0,1,1,4⟩, ⟨1,1,1,4⟩] := by decide
theorem instanceSuccess : let p := mass (run 1 id) (fun answer => answer == 2)
                          p.1 * ${den} = p.2 * ${num} ∧ p.2 > 0 := by
  have small : Nat.log2 1 = 0 := by rw [Nat.log2]; decide
  simp [run, execution, sampleLaw, sampled, finish, small]
  all_goals decide
end Candidate_HadamardRange
end QProblem_CyclicPeriod
#print axioms ${theorem}`, theorem)
  }
})

test('repeated Hadamards cancel amplitudes before the machine squares them', { skip: !process.env.LEAN }, async () => {
  const p = 'problem Zero { given oracle g : 0..1 -> 0..1 hidden k in {0} g(x) = k success >= 1 calls to g <= 0 }'
  const c = 'quantum Flip(g) { Qubit q = zero apply H to q apply H to q readout q as UInt1 } candidate Twice(g) { z = sample Flip(g) return z }'
  const script = `theorem verified : Solves := by
    intro k f hk hf
    subst k
    simp [run, block_Flip, block, advance, CandidateMachine.measure, distinctBases, List.filter,
      CandidateMachine.bind, pureAnswer, meets, mass, accepts, requiredSuccess, queryBudget]`
  await checkLean(generate(p, c, script), 'QProblem_Zero.Candidate_Twice.checked')
  await assert.rejects(checkLean(generate(p, c.replace('apply H to q apply H to q', 'apply H to q'), script), 'QProblem_Zero.Candidate_Twice.checked'), /unsolved goals/)
})
