import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { parseProblem, representativeOracle } from '../src/problems.ts'
import { checkCandidate, parseCandidate, quantumCircuitSource } from '../src/candidates.ts'
import { parseQSpec } from '../src/qspec.ts'

const example = (name: string) => readFileSync(new URL('../examples/boolean-parity/' + name, import.meta.url), 'utf8')
const parity = example('parity.qproblem')

test('a file-defined exact oracle and custom answer rule work through verification and export', () => {
  const problem = parseProblem(parity)
  const source = example('deutsch.qcandidate')
  const { rows, status } = checkCandidate(problem, source)
  assert.equal(status, 'Pass')
  assert.ok(rows.every(row => !row.invariant && row.calls === 1 && Math.abs(row.success - 1) < 1e-10))
  for (const t of problem.instances) {
    const text = quantumCircuitSource(parseCandidate(source), problem, 'ComparePhases', t)
    const query = parseQSpec(text).operations.find(op => op.query)?.query
    assert.deepEqual(query?.values, [t & 1, t >> 1])
  }
  assert.deepEqual(checkCandidate(problem, source.replace('return parity', 'return 0')).rows.map(r => r.status),
    ['Pass', 'Fail', 'Fail', 'Pass'])
  const relabeled = parseProblem(parity.replace('-> 0..1', '-> 0..1 up to relabeling'))
  assert.deepEqual(relabeled.tables, problem.tables)
  assert.equal(checkCandidate(relabeled, source).status, 'Inconclusive')
})

test('a candidate uses the selected problem and oracle for evaluation and circuit inspection', () => {
  const source = example('deutsch.qcandidate').replace('Deutsch(f)', 'Deutsch(input)').replace('sample ComparePhases(f)', 'sample ComparePhases(input)')
  const grover = readFileSync(new URL('../examples/families/grover.qproblem', import.meta.url), 'utf8')
  const search = parseProblem(grover.replace('preview 3', 'preview 1').replace(/\bf\b/g, 'markedBox'))
  const parityProblem = parseProblem(parity)
  for (const candidate of [source, source.replace('Deutsch(input)', 'Deutsch for OldProblem')]) {
    assert.equal(checkCandidate(parityProblem, candidate).status, 'Pass')
    const result = checkCandidate(search, candidate)
    assert.equal(result.status, 'Fail')
    assert.deepEqual(result.rows.map(r => r.status), ['Fail', 'Pass'])
    const circuit = quantumCircuitSource(parseCandidate(candidate), search, 'ComparePhases', 0)
    assert.deepEqual(parseQSpec(circuit).operations.find(op => op.query)?.query?.values, [1, 0])
    const tooWide = parseProblem(grover)
    assert.throws(() => checkCandidate(tooWide, candidate), /needs 3 address qubits/)
    assert.throws(() => quantumCircuitSource(parseCandidate(candidate), tooWide, 'ComparePhases', 0), /needs 3 address qubits/)
  }
  assert.throws(() => parseCandidate(source.replace('sample ComparePhases(input)', 'sample ComparePhases(typo)')), /Expected the candidate oracle input/)
})

test('oracle and helper blocks use fresh scoped variables, bounded loops, and early returns', () => {
  const source = `problem SeveralSteps {
    given oracle box : 0..3 -> 0..7
    let transform(n) {
      if n == 0 { return 1 } else { return 2 * n }
    }
    hidden k in {0, 2}
    box(x) {
      let total = k
      for i in 0..x {
        let step = transform(i)
        if i == 2 { return total }
        total = total + step
      }
      return total
    }
    success >= 1 calls to box <= 2
  }`
  const problem = parseProblem(source)
  assert.deepEqual(representativeOracle(problem, 0), [1, 3, 3, 3])
  assert.deepEqual(representativeOracle(problem, 2), [3, 5, 5, 5])
  for (const [from, to, error] of [
    ['return total\n    }', 'return step\n    }', /Unknown variable step/],
    ['total = total + step', 'k = total + step', /local declared with let/],
    ['return total\n    }', '\n    }', /return on every path/],
    ['0..x', '0..256', /at most 256/],
    ['return total\n    }', 'return 8\n    }', /output must be/],
  ] as const) assert.throws(() => parseProblem(source.replace(from, to)), error)
})

test('generic label promises support class keys, sparse labels, and checked equivalence relations', () => {
  const classRule = 'class(a) = 100 + (a mod 2)'
  const text = `problem MyPromise { given oracle box : 0..3 -> 0..1
    find t in 0..3 where t >= 2 such that ${classRule}
    success >= 1 calls to box <= 1 }`
  const problem = parseProblem(text)
  assert.deepEqual(problem.instances, [2, 3])
  assert.deepEqual(representativeOracle(problem, 2), [0, 1, 0, 1])
  const relation = 'for all a, b in 0..3: box(a) == box(b) iff '
  assert.deepEqual(parseProblem(text.replace(classRule, relation + 'a mod 2 == b mod 2')).tables, problem.tables)
  for (const bad of ['0', 'a <= b', '(a-b)*(a-b) <= 1']) {
    assert.throws(() => parseProblem(text.replace(classRule, relation + bad)), /equivalence relation/)
  }
  assert.throws(() => parseProblem(text.replace(classRule, 'class(a) = a')), /too few/)
  assert.throws(() => parseProblem(text.replace(classRule, 'box(a) = a')), /output must be/)
  assert.throws(() => parseProblem(text.replace('t >= 2', 't > 3')), /at least one/)
  assert.throws(() => parseProblem(text.replace(classRule, 'class(a) = missing(t)')), /Unknown function/)
})
