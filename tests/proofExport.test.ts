import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { createServer } from 'vite'
import { exportCandidateLean } from '../src/candidateLean.ts'
import { parseCandidate } from '../src/candidates.ts'
import { readProblemSpec } from '../src/problems.ts'

test('proof download uses the selected script and theorem for a fresh export', async () => {
  const read = (file: string) => readFileSync(new URL('../' + file, import.meta.url), 'utf8')
  const problem = read('examples/simon/xor-mask.qproblem')
  const candidate = read('examples/simon/fourier-recovery.qcandidate')
  const proof = 'examples/simon/fourier-recovery.lean'
  const machine = read('lean/CandidateMachine.lean')
  const server = await createServer({ server: { host: '127.0.0.1', port: 0 }, logLevel: 'error' })
  try {
    await server.listen()
    const origin = new URL(server.resolvedUrls!.local[0]).origin
    for (const [choice, resources] of [[proof, false], [proof, true], ['', false]] as const) {
      const response = await fetch(origin + '/api/candidate-proof', {
        method: 'POST', headers: { origin, 'Content-Type': 'application/json' },
        body: JSON.stringify({ action: 'export', problem, candidate, proof: choice, resources }),
      })
      assert.equal(response.status, 200)
      const { source } = await response.json()
      assert.equal(source, exportCandidateLean(readProblemSpec(problem), parseCandidate(candidate),
        machine, choice ? read(choice) : undefined, resources))
    }
  } finally { await server.close() }
})
