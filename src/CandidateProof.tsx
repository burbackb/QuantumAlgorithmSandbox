import { useEffect, useRef, useState } from 'react'
import type { SpecFile } from './candidateWorker'
import type { ProblemSpec } from './problems'
import { parseCandidate } from './candidates'
import { exportCandidateLean } from './candidateLean'
import machine from '../lean/CandidateMachine.lean?raw'

export function CandidateProof({ problem, candidate, spec }: { problem: SpecFile; candidate: SpecFile; spec: ProblemSpec }) {
  const [proofs, setProofs] = useState<{ id: string; name: string }[] | null>()
  const [choice, setChoice] = useState('')
  const [onlyBounds, setOnlyBounds] = useState(false)
  const hasBounds = Object.keys(spec.resources).length > 0
  const resources = hasBounds && onlyBounds
  const [message, setMessage] = useState('')
  const [proved, setProved] = useState(false)
  const [running, setRunning] = useState<'check' | 'export'>()
  const request = useRef<AbortController | null>(null)
  useEffect(() => {
    const fetcher = new AbortController()
    fetch('/api/candidate-proof', { signal: fetcher.signal }).then(async r => {
      if (!r.ok) throw new Error()
      const list: { id: string; name: string }[] = (await r.json()).proofs
      setProofs(list)
      const matches = list.filter(p => p.name === candidate.name.replace(/\.qcandidate$/i, '.lean'))
      if (matches.length === 1) setChoice(matches[0].id)
    }).catch(() => {
      if (!fetcher.signal.aborted) {
        setProofs(null)
        setMessage('Start the local workbench to select a proof or run Lean. Automatic proof export is available here.')
      }
    })
    return () => fetcher.abort()
  }, [candidate.name])
  useEffect(() => {
    setMessage('')
    setProved(false)
    setRunning(undefined)
    return () => { request.current?.abort() }
  }, [problem.source, candidate.source, choice, resources])

  async function run(action: 'check' | 'export') {
    const controller = new AbortController()
    request.current = controller
    setRunning(action)
    if (action === 'check') { setMessage(''); setProved(false) }
    try {
      if (action === 'export' && proofs === null && !choice) {
        download(exportCandidateLean(spec, parseCandidate(candidate.source), machine, undefined, resources))
        return
      }
      const response = await fetch('/api/candidate-proof', { method: 'POST', signal: controller.signal,
        headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ action, problem: problem.source, candidate: candidate.source, proof: choice, resources }) })
      const result = await response.json()
      if (controller.signal.aborted) return
      if (!response.ok) throw new Error(result.error || 'The local workbench could not prepare this proof.')
      if (action === 'export') download(result.source)
      else {
        if (!result.proved) throw new Error('Lean did not verify this pair.')
        setProved(true)
        setMessage(`Proved · ${result.theorem}`)
      }
    } catch (error) {
      if (!controller.signal.aborted) { setProved(false); setMessage(error instanceof Error ? error.message : String(error)) }
    } finally { if (!controller.signal.aborted) setRunning(undefined) }
  }
  function download(source: string) {
    const url = URL.createObjectURL(new Blob([source], { type: 'text/plain' }))
    const link = document.createElement('a')
    link.href = url
    link.download = candidate.name.replace(/\.qcandidate$/i, '') + '-' + problem.name.replace(/\.qproblem$/i, '') + (resources ? '-resources.lean' : '.lean')
    link.click()
    setTimeout(() => URL.revokeObjectURL(url), 1000)
  }
  return <section className="candidate-results pair-proof" aria-label="Lean verification">
    <h2>Lean verification</h2>
    <p>{candidate.name} against {problem.name} · {spec.sizes.size ? 'All declared sizes' : 'Fixed size'}</p>
    {hasBounds && <p>{Object.entries(spec.resources).map(([name, limit]) => `${name} ≤ ${limit.text}`).join(' · ')}</p>}
    <div className="actions">
      {hasBounds && <label>Goal <select value={resources ? 'resources' : 'all'} onChange={e => setOnlyBounds(e.target.value === 'resources')}>
        <option value="all">Correctness and resources</option><option value="resources">Time and space only</option>
      </select></label>}
      {!!proofs?.length && <label>Proof <select value={choice} onChange={event => setChoice(event.target.value)}>
        <option value="">Automatic</option>{proofs.map(p => <option key={p.id} value={p.id}>{p.id}</option>)}
      </select></label>}
      <button disabled={!proofs || !!running} onClick={() => run('check')}>{running === 'check' ? 'Checking…' : 'Check in Lean'}</button>
      <button disabled={proofs === undefined || !!running} onClick={() => run('export')}>{running === 'export' ? 'Exporting…' : choice ? 'Export proof' : 'Export goal'}</button>
    </div>
    {message && (proved ? <p data-verdict="Pass" role="status">{message}</p> :
      <pre role="status">{message.includes('error:') ? message.slice(message.indexOf('error:')) : message}</pre>)}
  </section>
}
