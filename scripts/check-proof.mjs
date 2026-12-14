import { readFileSync } from 'node:fs'
import { spawnSync } from 'node:child_process'
import { parseQSpec } from '../src/qspec.ts'
import { exportLean } from '../src/leanExport.ts'
import { readProblemSpec } from '../src/problems.ts'
import { exportProblemLean } from '../src/problemLean.ts'

try {
  const path = process.argv[2]
  if (!path || process.argv.length !== 3) throw new Error('Usage: npm run proof -- <file.qspec or file.qproblem>')
  const source = readFileSync(path, 'utf8')
  let name, input
  if (/\.qproblem$/i.test(path)) {
    const spec = readProblemSpec(source)
    name = spec.name
    input = exportProblemLean(spec)
  } else {
    const { proofCircuit } = parseQSpec(source)
    if (!proofCircuit) throw new Error('Expected a QSpec circuit block with a prove claim.')
    name = proofCircuit.name
    input = exportLean(proofCircuit)
  }
  const result = spawnSync(process.env.LEAN || 'lean', ['--stdin'], { input, encoding: 'utf8' })
  if (result.error) throw new Error(`Cannot start Lean. Set LEAN to lean.exe or put lean on PATH. ${result.error.message}`)
  process.stdout.write(result.stdout)
  process.stderr.write(result.stderr)
  process.exitCode = result.status ?? 1
  if (result.status === 0) console.log(`Lean checked ${name}.`)
} catch (error) {
  console.error(error.message)
  process.exitCode = 1
}
