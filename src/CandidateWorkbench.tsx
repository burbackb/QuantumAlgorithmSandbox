import { useEffect, useMemo, useRef, useState } from 'react'
import { parseCandidate } from './candidates'
import { candidateCircuit } from './candidateCircuit'
import type { CandidateCircuit } from './candidateCircuit'
import { previewProblem, readProblemSpec } from './problems'
import { exportProblemDefinitionLean, exportProblemLean } from './problemLean'
import machine from '../lean/CandidateMachine.lean?raw'
import { CandidateProof } from './CandidateProof'
import { downloadText } from './downloadText'
import type { Problem } from './problems'
import VerificationWorker from './candidateWorker?worker'
import type { Report, SpecFile } from './candidateWorker'
import period from '../examples/shor-period8/period8.qproblem?raw'

const defaultProblem = { name: 'period8.qproblem', source: period }
const isProblem = (file: SpecFile) => /\.qproblem$/i.test(file.name)
const percent = (value: number) => `${Number((value * 100).toFixed(4))}%`

function Results({ report }: { report: Report }) {
  if ('error' in report) return <p className="diagnostic" role="alert">{report.error}</p>
  const { problem } = report
  return <section className="candidate-results" aria-label="Candidate results">
    <h2>{problem.name} results</h2>
    <p>Required success ≥ {percent(problem.threshold)} per hidden value{problem.budget !== undefined && ` · At most ${problem.budget} oracle calls per execution`}</p>
    {Object.entries(problem.resourceLimits).map(([name, limit]) => <p key={name}>
      {name === 'time' ? 'Time' : 'Space'} ≤ {limit.text} · {limit.asymptotic ? 'Requires an all-size Lean proof' : `at most ${limit.value} ${name === 'time' ? 'steps' : 'bits + qubits'} in this preview`}</p>)}
    {report.candidates.map(item => <article key={item.file}>
      {'error' in item ? <><h3>{item.file}</h3><p className="diagnostic" role="alert">{item.error}</p></> : <>
        <h3>{item.result.name} <span data-verdict={item.result.status}>{item.result.status}</span></h3>
        <table><thead><tr><th>Hidden value ({problem.parameter})</th><th>Success</th><th>Max calls</th>
          {problem.resourceLimits.time && <th>Max steps</th>}{problem.resourceLimits.space && <th>Peak bits + qubits</th>}<th>Verdict</th></tr></thead>
          <tbody>{item.result.rows.map(row => <tr key={row.instance}><th scope="row">{row.instance}</th><td>{percent(row.success)}</td>
            <td>{row.calls}</td>{problem.resourceLimits.time && <td>{row.time}</td>}{problem.resourceLimits.space && <td>{row.space}</td>}
            <td data-verdict={row.status}>{row.status}</td></tr>)}</tbody></table>
        <details><summary>Oracle coverage and readouts</summary>
          {item.result.rows.map(row => <div key={row.instance} className="period-detail">
            <strong>{problem.parameter} = {row.instance}</strong>
            <p>{problem.labelMode === 'exact' ? 'Checked the oracle values defined in the problem.' :
              row.invariant ? 'All distinct class labels give the same readout probabilities.' :
              'Checked one representative oracle. Other label assignments may change the result.'}</p>
            {row.uncertainBudget && <p>Only branches at the numerical precision limit exceed a resource budget.</p>}
            {Object.entries(row.samples).map(([name, probabilities]) => <p key={name}><code>{name}</code>{' · '}
              {probabilities.flatMap((p, y) => p > 1e-12 ? [`${y} (${percent(p)})`] : []).join(', ')}</p>)}
          </div>)}
        </details>
      </>}
    </article>)}
  </section>
}

function inspect<T>(parse: () => T): { value?: T; error?: string } {
  try { return { value: parse() } }
  catch (issue) { return { error: issue instanceof Error ? issue.message : String(issue) } }
}

export function CandidateWorkbench({ openCircuit, onProblemChange }: {
  openCircuit: (document: CandidateCircuit) => void; onProblemChange: (problem: Problem | undefined) => void
}) {
  const [files, setFiles] = useState<SpecFile[]>([defaultProblem])
  const documents = useRef(files)
  function updateFiles(next: SpecFile[]) {
    documents.current = next
    setFiles(next)
  }
  const [active, setActive] = useState(defaultProblem.name)
  const [problemFile, setProblemFile] = useState(defaultProblem.name)
  const [choices, setChoices] = useState(new Map<string, Map<string, boolean>>())
  const [kernelName, setKernelName] = useState('')
  const [instanceChoice, setInstanceChoice] = useState<number>()
  const [report, setReport] = useState<Report>()
  const [running, setRunning] = useState(false)
  const [loading, setLoading] = useState(false)
  const [notice, setNotice] = useState('')
  const picker = useRef<HTMLInputElement>(null)
  const worker = useRef<Worker | null>(null)
  const original = useRef(new Map([[defaultProblem.name, defaultProblem.source]]))
  const current = files.find(file => file.name === active)!
  const problems = useMemo(() => files.filter(isProblem).map(file => {
    const { value: spec, error } = inspect(() => readProblemSpec(file.source))
    return { file, spec, ...(spec ? inspect(() => previewProblem(spec)) : { value: undefined, error }) }
  }), [files])
  const candidates = useMemo(() => files.filter(file => !isProblem(file)).map(file => ({
    file, ...inspect(() => parseCandidate(file.source)),
  })), [files])
  const problem = problems.find(p => p.file.name === problemFile)!
  useEffect(() => { onProblemChange(problem.value) }, [problem.value, onProblemChange])
  const currentCandidate = candidates.find(c => c.file.name === active)
  const checked = (name: string) => choices.get(problemFile)?.get(name) ?? true
  const selected = candidates.filter(c => checked(c.file.name))
  const proofCandidate = currentCandidate ?? (selected.length === 1 ? selected[0] : undefined)
  const kernels = Array.from(currentCandidate?.value?.kernels.keys() ?? [])
  const kernel = kernels.includes(kernelName) ? kernelName : kernels[0]
  const instances = problem.value?.instances ?? []
  const previewInstance = instanceChoice !== undefined && instances.includes(instanceChoice) ? instanceChoice : instances[0]
  useEffect(() => () => worker.current?.terminate(), [])

  function showSource(name: string) {
    setActive(name)
    setKernelName('')
    setNotice('')
  }

  function invalidate() {
    worker.current?.terminate()
    worker.current = null
    setRunning(false)
    setReport(undefined)
    setNotice('')
  }
  function verify() {
    invalidate()
    const runner = new VerificationWorker()
    worker.current = runner
    setRunning(true)
    runner.onmessage = (event: MessageEvent<Report>) => {
      if (worker.current !== runner) return
      invalidate()
      setReport(event.data)
    }
    runner.onerror = event => {
      if (worker.current !== runner) return
      invalidate()
      setNotice(event.message || 'The candidate checker could not run.')
    }
    runner.postMessage({ problem: problem.file, candidates: selected.map(c => c.file) })
  }
  async function openFiles(selection: File[]) {
    if (!selection.length) return
    setLoading(true)
    try {
      const incoming = await Promise.all(selection.map(async file => ({ name: file.name, source: await file.text() })))
      if (incoming.some(f => !/\.(qproblem|qcandidate)$/i.test(f.name)))
        throw new Error('Choose .qproblem and .qcandidate files.')
      if (new Set(incoming.map(f => f.name)).size !== incoming.length) throw new Error('Choose files with distinct names.')
      const newProblem = incoming.find(isProblem)
      const keep = files.filter(f => !incoming.some(newFile => newFile.name === f.name))
      const discardingEdits = files.some(f => !keep.includes(f) && original.current.get(f.name) !== f.source)
      if (discardingEdits && !window.confirm('Replace the edited specifications and discard their unexported changes?')) return
      invalidate()
      for (const f of incoming) original.current.set(f.name, f.source)
      updateFiles([...keep, ...incoming].sort((a, b) => Number(isProblem(b)) - Number(isProblem(a))))
      showSource((newProblem ?? incoming[0]).name)
      if (newProblem) setProblemFile(newProblem.name)
    } catch (issue) { setNotice(issue instanceof Error ? issue.message : 'Unable to read the selected files.') }
    finally { setLoading(false) }
  }
  function download(kind: 'source' | 'problem' | 'claim' = 'source') {
    let source = current.source
    let filename = current.name
    if (kind !== 'source') {
      if (!problem.spec) return
      try {
        source = kind === 'problem' ? exportProblemDefinitionLean(problem.spec, machine) : exportProblemLean(problem.spec)
        filename = problem.file.name.replace(/\.qproblem$/i, kind === 'problem' ? '-problem.lean' : '.lean')
      } catch (issue) { setNotice(issue instanceof Error ? issue.message : String(issue)); return }
    }
    downloadText(filename, source)
    if (kind === 'source') original.current.set(current.name, current.source)
  }
  return <main className="verification">
    <header className="verification-head"><h1>Candidate verification</h1>
      <div className="actions">
        <input ref={picker} type="file" multiple hidden accept=".qproblem,.qcandidate" onChange={event => {
          const selection = Array.from(event.currentTarget.files ?? [])
          event.currentTarget.value = ''
          void openFiles(selection)
        }} />
        <button disabled={loading} onClick={() => picker.current?.click()}>Open files</button>
        <button className="primary" disabled={loading || !problem.value || !selected.length} onClick={running ? invalidate : verify}>
          {running ? 'Cancel check' : selected.length ? `Check selected (${selected.length})` : 'Check selected'}</button>
      </div>
    </header>
    {notice && <p className="diagnostic" role="alert">{notice}</p>}
    <section aria-label="Verification selection" className="verification-selection">
      <div className="problem-choice">
        <label>Problem <select value={problemFile} disabled={loading} onChange={event => {
          invalidate()
          setProblemFile(event.target.value)
          if (isProblem(current)) showSource(event.target.value)
        }}>{problems.map(p => <option key={p.file.name} value={p.file.name}>{p.file.name}</option>)}</select></label>
        <button disabled={loading} aria-pressed={active === problemFile} onClick={() => showSource(problemFile)}>View problem</button>
        <button disabled={loading || !problem.spec} onClick={() => download('problem')}>Export problem (Lean)</button>
      </div>
      <fieldset disabled={loading}><legend>Candidates to check</legend>
        {candidates.map(c => <div className="candidate-choice" key={c.file.name}>
          <input type="checkbox" aria-label={`Include ${c.file.name}`} checked={checked(c.file.name)} onChange={event => {
          invalidate()
          const next = new Map(choices.get(problemFile)).set(c.file.name, event.target.checked)
          setChoices(new Map(choices).set(problemFile, next))
        }} />
          <button aria-pressed={active === c.file.name} onClick={() => showSource(c.file.name)}>{c.file.name}</button>
        </div>)}
        {!candidates.length && <p>Open a .qcandidate file to evaluate it against this problem.</p>}
      </fieldset>
    </section>
    {problem.error && <p className="diagnostic" role="alert">{problemFile} · {problem.error}</p>}
    <div className="verification-grid">
      <section className="verification-editor"><div className="actions source-actions">
        <h2>{current.name}</h2>
        <button onClick={() => download()}>Export file</button>
        {current === problem.file && problem.spec?.claim &&
          <button onClick={() => download('claim')}>Export oracle claim (Lean)</button>}
      </div>
        {current === problem.file && problem.spec?.claim && <p>Lean claim · {problem.spec.claim.text}
          {problem.spec.assumption && ` when ${problem.spec.assumption.text}`}
          {problem.spec.sizes.size > 0 && ` · All positive sizes (${[...problem.spec.sizes].map(([name, value]) => `preview ${name} = ${value}`).join(', ')})`}
        </p>}
        {currentCandidate?.error && <p className="diagnostic" role="alert">{currentCandidate.error}</p>}
        {!!kernels.length && problem.value && currentCandidate?.value && <div className="kernel-picker actions">
          <label>Quantum block <select value={kernel} onChange={e => setKernelName(e.target.value)}>
            {kernels.map(k => <option key={k}>{k}</option>)}</select></label>
          <label>Hidden value ({problem.value.parameter}) <select value={previewInstance} onChange={e => setInstanceChoice(Number(e.target.value))}>
            {instances.map(value => <option key={value}>{value}</option>)}</select></label>
          <button onClick={() => {
            try {
              openCircuit(candidateCircuit(active, problemFile, kernel, previewInstance,
                name => documents.current.find(f => f.name === name)!.source,
                (name, source) => {
                  invalidate()
                  updateFiles(documents.current.map(f => f.name === name ? { ...f, source } : f))
                }))
              setNotice('')
            } catch (issue) { setNotice(issue instanceof Error ? issue.message : String(issue)) }
          }}>Open in Circuit</button>
        </div>}
        <textarea key={active} aria-label={`Source for ${active}`} spellCheck={false} disabled={loading} value={current.source} onChange={event => {
          invalidate()
          updateFiles(files.map(f => f === current ? { ...f, source: event.target.value } : f))
        }} />
      </section>
      <div aria-live="polite">
        {proofCandidate && problem.spec && <CandidateProof key={problemFile + '/' + proofCandidate.file.name}
          problem={problem.file} candidate={proofCandidate.file} spec={problem.spec} />}
        {report ? <Results report={report} /> : <section className="candidate-results">
        <h2>Results</h2><p>{running ? 'Evaluating measurement outcomes…' : !selected.length
          ? 'Select a candidate to run a check.' : 'Ready to check the selected candidates.'}</p>
      </section>}</div>
    </div>
  </main>
}
