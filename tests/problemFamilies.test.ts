import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { exportProblemDefinitionLean, exportProblemLean } from '../src/problemLean.ts'
import { acceptsAnswer, parseProblem, readProblemSpec } from '../src/problems.ts'

const family = (name: string) => readFileSync(new URL('../examples/families/' + name + '.qproblem', import.meta.url), 'utf8')
const specialize = (source: string, n: number) => source.replace(/preview \d+/, 'preview ' + n)
const lean = (source: string) => exportProblemLean(readProblemSpec(source))
const families = ['grover', 'shor-period', 'dihedral']
const machine = readFileSync(new URL('../lean/CandidateMachine.lean', import.meta.url), 'utf8')
const definition = (source: string) => exportProblemDefinitionLean(readProblemSpec(source), machine)
const simon = readFileSync(new URL('../examples/simon/xor-mask.qproblem', import.meta.url), 'utf8')

test('the standalone problem states the candidate obligations without a candidate, preview or oracle claim', () => {
  const source = definition(simon)
  assert.equal(source, definition(specialize(simon, 80)))
  assert.match(source, /abbrev Execution := \(p_n : Nat\) → \(BitVec p_n → BitVec p_n\) → List Metered/)
  assert.match(source, /def Solves \(execution : Execution\) : Prop := Correct execution ∧ ResourceBounds execution/)
  assert.match(source, /∃ factor cutoff : Nat/)
  assert.doesNotMatch(source, /Candidate_FourierRecovery|theorem verified|sorry/)
  assert.match(definition(family('grover')), /def OracleClaim : Prop/)
})

test('Lean checks standalone definitions and distinguishes two proposed executions of a fixed problem', {skip: !process.env.LEAN}, () => {
  const check = (input: string) => spawnSync(process.env.LEAN!, ['--stdin'], {input, encoding: 'utf8'})
  for (const spec of [simon, family('grover')]) {
    const result = check(definition(spec))
    assert.equal(result.status, 0, result.stdout + result.stderr)
  }
  const fixed = definition('problem Fixed { given oracle f : 0..1 -> 0..1 find k in 0..0 f(x) = 0 success >= 1 }')
  for (const answer of [0, 1]) {
    const result = check(fixed + '\nopen CandidateMachine QProblem_Fixed\n' +
      `example : Solves (fun _ => pureAnswer ${answer}) := by\n` +
      '  intro k f hlo hhi hf hrange\n  have hk : k = 0 := by omega\n  subst k\n' +
      '  simp [meets, pureAnswer, mass, requiredSuccess, accepts]\n')
    assert.equal(result.status, answer, result.stdout + result.stderr)
    if (answer) assert.match(result.stdout, /⊢ False/)
  }
})

test('family previews instantiate the marked address, residue classes and reflection cosets', () => {
  for (const n of [1, 2, 3, 4]) {
    const N = 2 ** n
    for (const name of families) {
      const problem = parseProblem(specialize(family(name), n))
      assert.equal(problem.size, name === 'dihedral' ? 2 * N : N)
      const hidden = name === 'shor-period' ? Array.from({ length: n + 1 }, (_, i) => 2 ** i)
        : Array.from({ length: N }, (_, i) => i)
      assert.deepEqual(problem.instances, hidden)
      for (const k of hidden) {
        const table = problem.tables.get(k)!
        assert.ok(acceptsAnswer(problem, k, k))
        assert.ok(!acceptsAnswer(problem, k, k + 1))
        if (name === 'grover') assert.deepEqual(table, hidden.map(x => Number(x === k)))
        if (name === 'shor-period') {
          assert.equal(new Set(table).size, k)
          table.forEach((value, x) => assert.equal(table[(x + k) % N], value))
        }
        if (name === 'dihedral') {
          assert.equal(new Set(table.slice(0, N)).size, N)
          for (let x = 0; x < N; x++) assert.equal(table[x], table[N + (x + k) % N])
        }
      }
    }
  }
})

test('the symbolic statement is independent of the finite preview limit', () => {
  for (const name of families) {
    const source = family(name), large = specialize(source, 40)
    assert.throws(() => parseProblem(large), /preview domain/)
    assert.equal(lean(source), lean(large))
    assert.match(lean(source), /theorem claim \(p_n : Nat\)/)
  }
})

test('Lean checks all three families and a fixed user claim, and rejects a false claim', { skip: !process.env.LEAN }, () => {
  const check = (source: string) => spawnSync(process.env.LEAN!, ['--stdin'], { input: lean(source), encoding: 'utf8' })
  const fixed = `problem MyFlag {
    given oracle box : 0..3 -> 0..1
    find k in 0..3
    box(i) = i == k
    success >= 1 calls to box <= 4
    predicate at(g, i) = g(i) == 1
    prove at(box, k) when k != 0
  }`
  assert.doesNotMatch(lean(fixed), /p_n\b/)
  for (const source of [...families.map(family), fixed]) {
    const result = check(source)
    assert.equal(result.status, 0, result.stdout + result.stderr)
  }
  const incorrect = check(family('grover').replace('prove f(marked) == 1', 'prove f(marked) == 0'))
  assert.equal(incorrect.status, 1)
  assert.match(incorrect.stdout, /error:/)
})
