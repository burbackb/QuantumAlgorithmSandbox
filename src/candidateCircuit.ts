import { circuitPreview, parseCandidate, quantumCircuitSource } from './candidates.ts'
import { parseProblem } from './problems.ts'

export function candidateCircuit(file: string, problemFile: string, kernel: string, instance: number,
  read: (file: string) => string, write: (file: string, source: string) => void) {
  let source = read(file)
  let candidate = parseCandidate(source)
  const block = candidate.kernels.get(kernel)
  if (!block) throw new Error(`Unknown circuit ${kernel} in ${file}.`)
  let start = block.start, end = block.end
  let problemSource = read(problemFile), problem = parseProblem(problemSource)
  let blockName = kernel

  function selectedName(parsed: ReturnType<typeof parseCandidate>) {
    const entry = [...parsed.kernels].find(([, k]) => k.start >= start && k.end <= end)
    if (!entry) throw new Error('Enter a complete circuit declaration in Candidate source.')
    return entry[0]
  }

  function refresh() {
    const latest = read(file)
    if (latest !== source) {
      const parsed = parseCandidate(latest)
      if (!parsed.kernels.has(blockName)) blockName = selectedName(parseCandidate(source))
      const selected = parsed.kernels.get(blockName)
      if (!selected) throw new Error(`Select a circuit in ${file} to open its updated source.`)
      candidate = parsed
      start = selected.start
      end = selected.end
      source = latest
    }
    const latestProblem = read(problemFile)
    if (latestProblem !== problemSource) {
      problem = parseProblem(latestProblem)
      problemSource = latestProblem
    }
  }

  return {
    file, kernel, problemFile, instance, id: JSON.stringify([file, problemFile, kernel, instance]),
    get instanceName() { return `${candidate.name}-${blockName}-${problem.parameter}${instance}.qspec` },
    family() { refresh(); return source.slice(start, end) },
    candidateSource() { return read(file) },
    preview() { refresh(); return circuitPreview(candidate, problem, instance) },
    setFamily(declaration: string) {
      refresh()
      source = source.slice(0, start) + declaration + source.slice(end)
      end = start + declaration.length
      write(file, source)
    },
    concrete() {
      refresh()
      const parsed = parseCandidate(source)
      blockName = selectedName(parsed)
      return quantumCircuitSource(parsed, problem, blockName, instance)
    },
  }
}

export type CandidateCircuit = ReturnType<typeof candidateCircuit>
