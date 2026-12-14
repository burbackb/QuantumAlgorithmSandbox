import { checkCandidate } from './candidates.ts'
import { parseProblem } from './problems.ts'

export type SpecFile = { name: string; source: string }
export type CandidateReport = { file: string } & ({ result: ReturnType<typeof checkCandidate> } | { error: string })
export type Report = { problem: ReturnType<typeof parseProblem>; candidates: CandidateReport[] } | { error: string }
const message = (issue: unknown) => issue instanceof Error ? issue.message : String(issue)

self.onmessage = ({ data }: MessageEvent<{ problem: SpecFile; candidates: SpecFile[] }>) => {
  let report: Report
  try {
    const problem = parseProblem(data.problem.source)
    const candidates = data.candidates.map(({ name: file, source }) => {
      try { return { file, result: checkCandidate(problem, source) } }
      catch (issue) { return { file, error: message(issue) } }
    })
    report = { problem, candidates }
  } catch (issue) { report = { error: `${data.problem.name} — ${message(issue)}` } }
  self.postMessage(report)
}
