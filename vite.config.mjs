import { readFileSync, readdirSync } from 'node:fs'
import { basename, delimiter, join, relative, resolve } from 'node:path'
import { defineConfig } from 'vite'
import { exportCandidateLean } from './src/candidateLean.ts'
import { parseCandidate } from './src/candidates.ts'
import { readProblemSpec } from './src/problems.ts'
import { checkLean } from './scripts/run-lean.mjs'

// Lean proof scripts are local executable code. Only the server chooses their paths.
function proofFiles() {
  const paths = readdirSync('examples', { recursive: true, withFileTypes: true })
    .filter(entry => entry.isFile() && entry.name.endsWith('.lean'))
    .map(entry => join(entry.parentPath, entry.name))
  paths.push(...(process.env.WORKBENCH_LEAN_PROOFS || '').split(delimiter).filter(Boolean))
  return new Map(paths.map(path => [relative('.', resolve(path)).replaceAll('\\', '/'), resolve(path)]))
}

function localLean(server) {
  let busy = false
  const proofs = proofFiles()
  server.middlewares.use('/api/candidate-proof', async (req, res) => {
    const send = (status, body) => {
      res.writeHead(status, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store' })
      res.end(JSON.stringify(body))
    }
    if (!['127.0.0.1', '::1', '::ffff:127.0.0.1'].includes(req.socket.remoteAddress)
      || !/^(localhost|127\.0\.0\.1|\[::1\])(:\d+)?$/i.test(req.headers.host || ''))
      return send(403, { error: 'Lean checking is available on localhost.' })
    if (req.method === 'GET') return send(200, { proofs: [...proofs.keys()].map(id => ({ id, name: basename(id) })) })
    if (req.method !== 'POST' || req.headers.origin !== 'http://' + req.headers.host || req.headers['content-type'] !== 'application/json')
      return send(403, { error: 'Expected a request from the local workbench.' })
    try {
      const chunks = []
      let bytes = 0
      for await (const part of req) {
        bytes += part.length
        if (bytes > 256 * 1024) throw new Error('Specifications exceed the 256 KiB check limit.')
        chunks.push(part)
      }
      const data = JSON.parse(Buffer.concat(chunks).toString('utf8'))
      if (typeof data.problem !== 'string' || typeof data.candidate !== 'string') throw new Error('Expected problem and candidate sources.')
      if (data.proof && !proofs.has(data.proof)) throw new Error('Unknown local proof.')
      const problem = readProblemSpec(data.problem), candidate = parseCandidate(data.candidate)
      const machine = readFileSync('lean/CandidateMachine.lean', 'utf8')
      const script = data.proof ? readFileSync(proofs.get(data.proof), 'utf8') : undefined
      const resources = data.resources === true
      const source = exportCandidateLean(problem, candidate, machine, script, resources)
      if (data.action === 'export') return send(200, { source })
      if (busy) return send(409, { error: 'Another Lean check is running.' })
      const theorem = `QProblem_${problem.name}.Candidate_${candidate.name}.${resources ? 'checkedResources' : 'checked'}`
      busy = true
      try {
        await checkLean(source, theorem)
        send(200, { proved: true, theorem })
      } finally { busy = false }
    } catch (error) {
      send(422, { error: error.message })
    }
  })
}

export default defineConfig({
  plugins: [{ name: 'local-candidate-proof', configureServer: localLean, configurePreviewServer: localLean }],
})
