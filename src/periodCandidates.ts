// Compatibility exports for earlier workbench integrations.
import { parseProblem } from './problems.ts'
import { checkCandidate as verify } from './candidates.ts'
export { representativeOracle } from './problems.ts'
export { parseCandidate, quantumCircuitSource } from './candidates.ts'

export function parsePeriodProblem(source: string) {
  const problem = parseProblem(source)
  return { ...problem, periods: problem.instances }
}
export { parsePeriodProblem as parseProblem }

export function checkCandidate(...args: Parameters<typeof verify>) {
  const result = verify(...args)
  return { ...result, rows: result.rows.map(row => ({ ...row, period: row.instance })) }
}
