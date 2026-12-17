import { readFileSync } from 'node:fs'
import { checkLean } from './run-lean.mjs'
import { parseQSpec } from '../src/qspec.ts'
import { exportLean } from '../src/leanExport.ts'
import { readProblemSpec } from '../src/problems.ts'
import { exportProblemLean } from '../src/problemLean.ts'
import { parseCandidate } from '../src/candidates.ts'
import { exportCandidateLean } from '../src/candidateLean.ts'

try {
  const args = process.argv.slice(2)
  const resourceOnly = args[0] === '--resources'
  if (resourceOnly) args.shift()
  const [path, candidatePath, proofPath] = args
  if (!path || args.length > 3 || (resourceOnly && !candidatePath) || (candidatePath && (!/\.qproblem$/i.test(path) || !/\.qcandidate$/i.test(candidatePath))))
    throw new Error('Usage: npm run proof -- exported.lean | file.qspec | [--resources] problem.qproblem [candidate.qcandidate [proof.lean]]')
  const source = readFileSync(path, 'utf8')
  let name, input, audited
  if (/\.lean$/i.test(path)) {
    audited = /(?:^|\n)#print axioms (QProblem_\w+\.Candidate_\w+\.(?:checked|checkedResources))\s*$/.exec(source)?.[1]
    if (!audited) throw new Error('Expected an exported candidate proof ending in the paired theorem’s #print axioms command.')
    name = audited
    input = source
  } else if (/\.qproblem$/i.test(path)) {
    const spec = readProblemSpec(source)
    name = spec.name
    if (candidatePath) {
      const candidate = parseCandidate(readFileSync(candidatePath, 'utf8'))
      const machine = readFileSync(new URL('../lean/CandidateMachine.lean', import.meta.url), 'utf8')
      input = exportCandidateLean(spec, candidate, machine, proofPath ? readFileSync(proofPath, 'utf8') : undefined, resourceOnly)
      audited = `QProblem_${spec.name}.Candidate_${candidate.name}.${resourceOnly ? 'checkedResources' : 'checked'}`
      name = `${resourceOnly ? 'resource bounds for ' : ''}${candidate.name} against ${spec.name}`
    } else input = exportProblemLean(spec)
  } else {
    const { proofCircuit } = parseQSpec(source)
    if (!proofCircuit) throw new Error('Expected a QSpec circuit block with a prove claim.')
    name = proofCircuit.name
    input = exportLean(proofCircuit)
  }
  process.stdout.write(await checkLean(input, audited))
  console.log(`Lean checked ${name}.`)
} catch (error) {
  console.error(error.message)
  process.exitCode = 1
}
