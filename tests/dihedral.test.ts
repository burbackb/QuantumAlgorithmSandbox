import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { checkCandidate, parseCandidate, parseProblem, quantumCircuitSource, representativeOracle } from '../src/periodCandidates.ts'
import { parseQSpec } from '../src/qspec.ts'
import { layoutCircuit } from '../src/qasm.ts'
import { buildTrace } from '../src/trace.ts'

const file = (name: string) => readFileSync(new URL('../examples/dihedral/' + name, import.meta.url), 'utf8')
const near = (a: number, b: number) => assert.ok(Math.abs(a - b) < 1e-10, `${a} differs from ${b}`)

test('reflection trials reproduce the three-query predictions for every shift', () => {
  for (const n of [4, 8]) {
    const problem = parseProblem(file(`d${n}.qproblem`))
    for (const trial of ['pair-tests', 'phase-only', 'amplify']) {
      const report = checkCandidate(problem, file(`d${n}-${trial}.qcandidate`))
      assert.equal(report.status, trial === 'amplify' ? 'Pass' : 'Fail')
      assert.equal(report.rows.length, n)
      for (const row of report.rows) {
        assert.ok(row.invariant)
        assert.ok(row.calls <= 3)
        const expected = trial === 'amplify' ? (3 - 4 / n) ** 2 / n : trial === 'phase-only' ? 1 / n
          : row.instance < 4 ? 2 ** -row.instance : 0
        near(row.success, expected)
      }
    }
  }
})

test('circuit trace agrees with verification on noncanonical coset labels', () => {
  for (const [n, labels] of [[4, [3, 0, 2, 1]], [8, [5, 1, 6, 0, 3, 2, 4, 7]]] as const) {
    const problem = parseProblem(file(`d${n}.qproblem`))
    const candidate = parseCandidate(file(`d${n}-amplify.qcandidate`))
    for (const s of problem.instances) {
      const oracle = [...labels, ...Array<number>(n)]
      for (let x = 0; x < n; x++) oracle[n + (x + s) % n] = labels[x]
      const source = quantumCircuitSource(candidate, problem, 'AmplifyMatch', s)
      const program = parseQSpec(source.replace(/^oracle f = .*$/m, `oracle f = [${oracle.join(', ')}]`))
      const trace = buildTrace(program, layoutCircuit(program))
      const state = trace.transitions.get(program.operations.at(-2)!)!.state!
      const at = (n + s) * n + labels[0]
      near(state[at][0] ** 2 + state[at][1] ** 2, (3 - 4 / n) ** 2 / n)
    }
  }
})

test('a phase that distinguishes two unequal labels loses the all-label guarantee', () => {
  const problem = parseProblem(file('d4.qproblem').replace('2/3', '0'))
  const text = file('d4-amplify.qcandidate').replace('for x in 1..3', 'out[1] = (-1) * in[1]\n  for x in 2..3')
  assert.equal(checkCandidate(problem, text).status, 'Inconclusive')
})

test('square subgroup masks and representative oracles implement the ten left coset partitions', () => {
  const problem = parseProblem(file('square-subgroups.qproblem'))
  const report = checkCandidate(problem, file('square-membership.qcandidate'))
  assert.deepEqual(problem.instances.toSorted((a, b) => a - b), [1, 5, 15, 17, 33, 65, 85, 129, 165, 255])
  assert.equal(report.status, 'Pass')
  assert.equal(Math.max(...report.rows.map(r => r.calls)), 18)
  for (const row of report.rows) {
    assert.ok(row.invariant)
    near(row.success, 1)
    const labels = representativeOracle(problem, row.instance)
    for (let g = 0; g < 8; g++) {
      for (let h = 0; h < 8; h++) {
        // If g = R^x F^b, g^-1 h has rotation (-1)^b (y-x).
        const delta = ((g < 4 ? 1 : -1) * ((h % 4) - (g % 4)) + 4) % 4
        const relative = ((g ^ h) & 4) + delta
        assert.equal(labels[g] === labels[h], Boolean(row.instance & (1 << relative)))
      }
    }
  }
})
