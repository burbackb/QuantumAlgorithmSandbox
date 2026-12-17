import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { createRoot } from 'react-dom/client'
import * as monaco from 'monaco-editor/esm/vs/editor/editor.api'
import 'monaco-editor/esm/vs/editor/contrib/find/browser/findController'
import EditorWorker from 'monaco-editor/esm/vs/editor/editor.worker?worker'
import { gates, layoutCircuit } from './qasm'
import type { Edit, Gate, Span } from './qasm'
import { example, parseQSpec, QSpecError, qspecPlacement, placeStatement } from './qspec'
import type { Operation, Program } from './qspec'
import type { Problem } from './problems'
import { exportLean } from './leanExport'
import { ShadowView } from './ShadowView'
import { timeGrid } from './timeGrid'
import type { TimeStep } from './timeGrid'
import { StepHandle } from './StepHandle'
import { basisResizeHint, useBasisColumn } from './useBasisColumn'
import { CandidateWorkbench } from './CandidateWorkbench'
import type { CandidateCircuit } from './candidateCircuit'
import './style.css'

self.MonacoEnvironment = { getWorker: () => new EditorWorker() }
monaco.languages.register({ id: 'qspec' })
monaco.languages.setMonarchTokensProvider('qspec', {
  tokenizer: { root: [
    [/\b(?:circuit|quantum|each|last|inputWidth|outputWidth|size|nat|preview|predicate|forall|domain|prove|when|residue|uniform|zero|ControlledShift|oracle|query|readout|as|UInt\d*)\b/, 'keyword'],
    [/#.*$/, 'comment'],
    [/\/\/.*$/, 'comment'],
    [/\/\*/, 'comment', '@comment'],
    [/"[^"]*"/, 'string'],
    [/\|[^<>⟨⟩|\r\n]*[>⟩]|[<⟨][^<>⟨⟩|\r\n]*\|/, 'string'],
    [/\b(?:Qubit|QReg|Bit|Gate|Unitary|State|Amplitudes?|AmplitudeRule|for|in|out|sum|Matrix|BasisAction|apply|to|on|prep|visualize|assert|measure|reset|barrier|ToQubits|ToGate|ToUnitary|ToMatrix|ToBasisAction|ToState|ToAmplitudes|StateFromAmplitudes|AmplitudeOf)\b/, 'keyword'],
    [/\b(?:pi|tau|euler|i)\b/, 'constant'],
    [/\b\d+(?:\.\d+)?\b/, 'number'],
    [/[a-zA-Z_]\w*/, 'identifier'],
  ], comment: [[/\*\//, 'comment', '@pop'], [/./, 'comment']] },
})
monaco.editor.defineTheme('workbench', {
  base: 'vs-dark', inherit: true,
  rules: [
    { token: 'keyword', foreground: 'B9A0FF' },
    { token: 'comment', foreground: '8995AA' },
    { token: 'string', foreground: '8FDBBC' },
    { token: 'number', foreground: 'FFBC8A' },
    { token: 'constant', foreground: 'FFBC8A' },
  ],
  colors: {
    'editor.background': '#131824', 'editor.foreground': '#E1E8F6',
    'editorLineNumber.foreground': '#818EA5', 'editor.lineHighlightBackground': '#1B2334',
    'editor.selectionBackground': '#433C73',
  },
})

const initialCircuit = parseQSpec(example)
const palette: Gate[] = ['h', 'x', 'y', 'z', 's', 't', 'rx', 'ry', 'rz', 'p',
  'cx', 'cy', 'cz', 'swap', 'ccx', 'measure', 'reset', 'barrier']
const specialLabels: Partial<Record<Gate, string>> = { measure: 'M', reset: '|0⟩', barrier: '┆' }
const label = (gate: string) => specialLabels[gate as Gate] ?? (gate.length <= 4 ? gate.toUpperCase() : gate)
const controlled = new Set<Gate>(['cx', 'cy', 'cz', 'ccx'])

type LinkedEditor = { document: CandidateCircuit; mode: 'instance' | 'family' }
const sameSource = (a: string, b: string) => a.replace(/\r\n/g, '\n') === b.replace(/\r\n/g, '\n')

function App() {
  const [view, setView] = useState<'circuit' | 'candidates'>('circuit')
  const editorHost = useRef<HTMLDivElement>(null)
  const editorRef = useRef<monaco.editor.IStandaloneCodeEditor | null>(null)
  const fileInput = useRef<HTMLInputElement>(null)
  const savedSource = useRef(example)
  const [linked, setLinked] = useState<LinkedEditor>()
  const activeLink = useRef<LinkedEditor | undefined>(undefined)
  const switching = useRef(false)
  const drafts = useRef(new Map<string, { text: string; original: string }>())
  const instanceOriginal = useRef('')
  const [navigationError, setNavigationError] = useState('')
  const [fileName, setFileName] = useState('circuit.qspec')
  const [opening, setOpening] = useState(false)
  const [documentId, setDocumentId] = useState(0)
  const current = useRef<Program | null>(initialCircuit)
  const previewProblem = useRef<Problem | undefined>(undefined)
  const [circuit, setCircuit] = useState(initialCircuit)
  const [error, setError] = useState('')
  const [notice, setNotice] = useState('')
  const [selected, setSelected] = useState<Operation>()
  const [armed, setArmed] = useState<Gate>()
  const [targets, setTargets] = useState<string[]>([])
  const [pendingColumn, setPendingColumn] = useState<number>()
  const [hovered, setHovered] = useState<{ wire: string; column: number }>()
  const [angle, setAngle] = useState('')
  const [split, setSplit] = useState(39)
  const [stepSpacing, setStepSpacing] = useState(64)
  const { basisWidth, handlers: basisColumnHandlers } = useBasisColumn()
  const [stepOffsets, setStepOffsets] = useState<Record<number, number>>({})
  const layout = useRef<HTMLDivElement>(null)
  const circuitScroll = useRef<HTMLDivElement>(null)
  const shadowScroll = useRef<HTMLDivElement>(null)
  const draggingGate = useRef<Gate | undefined>(undefined)

  function parseEditor(source: string) {
    const link = activeLink.current
    return parseQSpec(source, undefined, previewProblem.current, link?.mode === 'family' ? link.document.preview() : undefined)
  }

  const onProblemChange = useCallback((problem: Problem | undefined) => {
    previewProblem.current = problem
    if (editorRef.current && current.current?.proofCircuit?.oracles.some(f => f.kind === 'input' && f.preview?.kind === 'problem')) {
      const next = parseQSpec(editorRef.current.getValue(), undefined, problem)
      current.current = next
      setCircuit(next)
      setSelected(undefined)
    }
  }, [])

  useEffect(() => {
    const model = monaco.editor.createModel(example, 'qspec')
    savedSource.current = model.getValue()
    const editor = monaco.editor.create(editorHost.current!, {
      model, theme: 'workbench', automaticLayout: true, minimap: { enabled: false },
      fontSize: 14, lineHeight: 25, padding: { top: 18 }, tabSize: 2,
      scrollBeyondLastLine: false, wordWrap: 'on', renderValidationDecorations: 'on',
    })
    editorRef.current = editor
    const onChange = model.onDidChangeContent(() => {
      const source = model.getValue()
      try {
        const link = activeLink.current
        if (link && !switching.current) {
          if (link.mode === 'family') link.document.setFamily(source)
          else if (sameSource(source, instanceOriginal.current)) drafts.current.delete(link.document.id)
          else drafts.current.set(link.document.id, { text: source, original: instanceOriginal.current })
        }
        const next = parseEditor(source)
        current.current = next
        setCircuit(next)
        setError('')
        monaco.editor.setModelMarkers(model, 'qspec', [])
      } catch (issue) {
        current.current = null
        const message = issue instanceof Error ? issue.message : String(issue)
        setError(message)
        const span = issue instanceof QSpecError ? issue.span : { start: 0, end: 1 }
        const start = model.getPositionAt(span.start)
        const end = model.getPositionAt(span.end)
        monaco.editor.setModelMarkers(model, 'qspec', [{
          severity: monaco.MarkerSeverity.Error, message,
          startLineNumber: start.lineNumber, startColumn: start.column,
          endLineNumber: end.lineNumber, endColumn: end.column,
        }])
      }
      setSelected(undefined)
      setNotice('')
      setTargets([])
      setPendingColumn(undefined)
      setHovered(undefined)
    })
    const onCursor = editor.onDidChangeCursorPosition(({ position }) => {
      const offset = model.getOffsetAt(position)
      setSelected(current.current?.operations.find(operation => operation.start <= offset && offset < operation.end))
    })
    return () => {
      onChange.dispose()
      onCursor.dispose()
      editor.dispose()
      model.dispose()
      editorRef.current = null
    }
  }, [])

  useEffect(() => { setAngle(selected?.angle ?? '') }, [selected])

  function range(span: Span) {
    const model = editorRef.current!.getModel()!
    const start = model.getPositionAt(span.start)
    const end = model.getPositionAt(span.end)
    return monaco.Range.fromPositions(start, end)
  }

  function apply(change: Edit | Edit[]) {
    if (activeLink.current?.mode === 'family') {
      setNotice('Edit the parameterized declaration in the source editor.')
      return false
    }
    const editor = editorRef.current!
    let source = editor.getValue()
    const edits = (Array.isArray(change) ? [...change] : [change]).sort((a, b) => b.start - a.start)
    try {
      for (const edit of edits) source = source.slice(0, edit.start) + edit.text + source.slice(edit.end)
      parseQSpec(source, undefined, previewProblem.current)
    } catch (issue) {
      if (!(issue instanceof QSpecError)) throw issue
      setNotice(issue.message)
      return false
    }
    editor.pushUndoStop()
    editor.executeEdits('workbench', edits.map(edit => ({ range: range(edit), text: edit.text })))
    editor.pushUndoStop()
    return true
  }

  function select(operation: Operation, source: Span = operation) {
    if (!current.current) return
    const editor = editorRef.current!
    const externalDefinition = activeLink.current?.mode === 'family' && 'text' in source &&
      editor.getValue().slice(source.start, source.end) !== source.text
    const selection = range(externalDefinition ? operation : source)
    editor.setSelection(selection)
    editor.revealRangeInCenterIfOutsideViewport(selection)
    setSelected(operation)
  }

  function arm(gate: Gate) {
    setArmed(gate)
    setTargets([])
    setPendingColumn(undefined)
    setNotice('')
  }

  function cancelPlacement() {
    setArmed(undefined)
    setTargets([])
    setPendingColumn(undefined)
    setHovered(undefined)
    setNotice('')
  }

  function startDrag(event: React.DragEvent, gate: Gate) {
    if (gate !== armed) arm(gate)
    draggingGate.current = gate
    event.dataTransfer.setData('text/plain', gate)
    event.dataTransfer.effectAllowed = 'copy'
  }

  function endDrag() {
    draggingGate.current = undefined
    setHovered(undefined)
  }

  function dropCell(event: React.DragEvent<HTMLDivElement>) {
    if (!draggingGate.current || !current.current) return
    const bounds = event.currentTarget.getBoundingClientRect()
    const column = grid.columnAt(event.clientX - bounds.left)
    const row = Math.round((event.clientY - bounds.top - 60) / 60)
    const wire = current.current.wires[row]
    if (wire && column >= 0 && column < columns) return { wire, column }
  }

  function place(wire: string, clickedColumn: number, gate = armed) {
    if (!gate || !current.current) return
    const previous = gate === armed ? targets : []
    const column = previous.length ? pendingColumn! : clickedColumn
    if (previous.includes(wire)) {
      setNotice('Choose a different qubit for this gate.')
      return
    }
    const next = [...previous, wire]
    setNotice('')
    if (next.length < gates[gate][0]) {
      setArmed(gate)
      setTargets(next)
      setPendingColumn(column)
      return
    }
    const source = editorRef.current!.getValue()
    const before = positioned.find(entry => entry.column >= column)?.operation
    const expression = gate.toUpperCase()
    if (apply(qspecPlacement(source, expression, next, column, before))) cancelPlacement()
  }

  function addQubit() {
    const source = editorRef.current!.getValue()
    const occupied = new Set([...circuit.bindings.keys(), ...circuit.wires, ...circuit.bits].map(wire => wire.split('[')[0]))
    let index = circuit.wires.length
    while (occupied.has(`q${index}`)) index++
    const newline = source.includes('\r\n') ? '\r\n' : '\n'
    apply({ start: source.length, end: source.length, text: `${newline}Qubit q${index}${newline}` })
  }

  function prepareState(expression: string, wires: string[], column: number) {
    const source = editorRef.current!.getValue()
    const before = positioned.find(entry => entry.column >= column)?.operation
    return apply(placeStatement(source, `prep ${expression} to (${wires.join(', ')})`, column, before))
  }

  function addShadow(name: string, expression: string, wires: string[], column: number) {
    const source = editorRef.current!.getValue()
    const newline = source.includes('\r\n') ? '\r\n' : '\n'
    const before = positioned.find(entry => entry.column >= column)?.operation
    const edit = qspecPlacement(source, name, wires, column, before)
    const prefix = edit.text.startsWith(newline) ? newline : ''
    edit.text = `${prefix}Unitary ${name}_Unitary = ${expression}${newline}Gate ${name} = ToGate(${name}_Unitary)${newline}${edit.text.slice(prefix.length)}`
    return apply(edit)
  }

  function syncScroll(from: HTMLDivElement | null, to: HTMLDivElement | null) {
    if (from && to && to.scrollLeft !== from.scrollLeft) to.scrollLeft = from.scrollLeft
  }

  function display(name: string, source: string, link?: LinkedEditor) {
    const editor = editorRef.current!
    if (!activeLink.current && editor.getValue() !== savedSource.current &&
        !window.confirm('Open this circuit and discard your unexported circuit changes?')) return
    setNavigationError('')
    activeLink.current = link
    setLinked(link)
    switching.current = true
    try { editor.setValue(source) } finally { switching.current = false }
    editor.setPosition({ lineNumber: 1, column: 1 })
    editor.setScrollTop(0)
    savedSource.current = editor.getValue()
    setFileName(name)
    setDocumentId(id => id + 1)
    setStepOffsets({})
    cancelPlacement()
    setView('circuit')
  }

  function showLinked(document: CandidateCircuit, mode: LinkedEditor['mode']) {
    if (mode === 'family') display(document.file, document.family(), { document, mode })
    else {
      const draft = drafts.current.get(document.id)
      const baseline = draft?.original ?? document.concrete()
      instanceOriginal.current = baseline
      display(document.instanceName, draft?.text ?? baseline, { document, mode })
    }
  }

  function switchLinked(mode: LinkedEditor['mode']) {
    if (!linked) { setView('circuit'); return }
    if (view === 'circuit' && linked.mode === mode) return
    try { showLinked(linked.document, mode) }
    catch (issue) { setNavigationError(issue instanceof Error ? issue.message : String(issue)) }
  }

  function regenerateInstance() {
    if (linked?.mode !== 'instance') return
    try {
      const source = linked.document.concrete()
      if (!window.confirm('Replace this edited instance copy with the current candidate circuit?')) return
      drafts.current.delete(linked.document.id)
      instanceOriginal.current = source
      display(linked.document.instanceName, source, linked)
    } catch (issue) { setNavigationError(issue instanceof Error ? issue.message : String(issue)) }
  }

  async function openFile(file: File) {
    setOpening(true)
    try {
      const source = await file.text()
      parseQSpec(source, undefined, previewProblem.current)
      display(file.name, source)
    } catch (issue) {
      setNotice(`Could not open ${file.name}. ${issue instanceof Error ? issue.message : 'File read failed.'}`)
    } finally {
      setOpening(false)
    }
  }

  function download(lean = false) {
    if (lean && !current.current?.proofCircuit) return
    const source = lean ? exportLean(current.current!.proofCircuit!) : linked?.mode === 'family'
      ? linked.document.candidateSource() : editorRef.current!.getValue()
    const url = URL.createObjectURL(new Blob([source], { type: 'text/plain' }))
    const link = document.createElement('a')
    link.href = url
    link.download = lean ? fileName.replace(/(?:\.qspec)?$/i, '.lean') : fileName
    link.click()
    if (lean) setNotice('Lean file exported. Run Lean to check the claim.')
    else savedSource.current = source
    window.setTimeout(() => URL.revokeObjectURL(url), 1000)
  }

  function history(action: 'undo' | 'redo') {
    editorRef.current?.trigger('workbench', action, null)
  }

  const positioned = useMemo(() => layoutCircuit(circuit), [circuit])
  const editableCircuit = linked?.mode !== 'family' && !error && !circuit.proofCircuit && (circuit.declaredWires || !circuit.wires.length) && circuit.operations.every(operation => operation.editable)
  const columns = Math.max(5, ...positioned.map(({ column }) => column + 2))
  const grid = useMemo(() => timeGrid(columns, stepSpacing, stepOffsets, basisWidth), [columns, stepSpacing, stepOffsets, basisWidth])
  function resizeStep(step: TimeStep, gap: number) {
    const offset = Math.max(step.minGap, Math.round(gap)) - step.baseGap
    setStepOffsets(current => (current[step.column] ?? 0) === offset ? current : { ...current, [step.column]: offset })
  }
  const nextOperand = armed && controlled.has(armed)
    ? targets.length < gates[armed][0] - 1 ? 'a control qubit' : 'the target qubit'
    : targets.length ? 'the other qubit' : 'a qubit'
  const placement = armed && (pendingColumn === undefined
    ? `Choose a time slot on ${nextOperand} for ${armed.toUpperCase()}.`
    : `${armed.toUpperCase()} at step ${pendingColumn + 1}. Drag the marker or click ${nextOperand}.`)
  const ghostRows = targets.map(wire => circuit.wires.indexOf(wire))
  const previewRows = hovered ? [...ghostRows, circuit.wires.indexOf(hovered.wire)] : ghostRows
  const previewTop = Math.min(...previewRows)
  const previewBottom = Math.max(...previewRows)
  const activeColumn = pendingColumn ?? hovered?.column

  return (
    <div className="app" onKeyDown={event => {
      if (event.key === 'Escape') cancelPlacement()
    }}>
      <header className="topbar">
        <div className="brand"><span className="logo" aria-hidden="true">◈</span> Quantum Workbench</div>
        <nav className="actions" aria-label="Workbench view">
          <button aria-pressed={view === 'circuit'} onClick={() => { if (view !== 'circuit') switchLinked(linked?.mode ?? 'instance') }}>Circuit</button>
          <button aria-pressed={view === 'candidates'} onClick={() => setView('candidates')}>Candidates</button>
        </nav>
        <div className="actions" hidden={view !== 'circuit'}>
          <button onClick={() => history('undo')}>Undo</button>
          <button onClick={() => history('redo')}>Redo</button>
          <input hidden type="file" accept=".qspec" ref={fileInput} onChange={event => {
            const file = event.currentTarget.files?.[0]
            event.currentTarget.value = ''
            if (file) void openFile(file)
          }} />
          <button disabled={opening} onClick={() => fileInput.current?.click()}>Open QSpec</button>
          <button className="primary" onClick={() => download()}>{linked?.mode === 'family' ? 'Export candidate' : 'Export QSpec'}</button>
          <button disabled={!!error || !circuit.proofCircuit} onClick={() => download(true)}
            title={error ? 'Fix the QSpec diagnostic to export.' : !circuit.proofCircuit
              ? 'Lean export requires a circuit block with a prove claim.' : 'Export this circuit and its claim to Lean.'}>Export Lean</button>
        </div>
      </header>
      {navigationError && <div className="diagnostic" role="alert">{navigationError}</div>}
      <div hidden={view !== 'candidates'}><CandidateWorkbench openCircuit={doc => {
        try { showLinked(doc, 'instance') }
        catch { showLinked(doc, 'family') }
      }} onProblemChange={onProblemChange} /></div>
      <main hidden={view !== 'circuit'} className="workspace" ref={layout} style={{ '--source-width': `${split}%` } as React.CSSProperties}>
        <div className="diagrams" {...basisColumnHandlers} style={{ '--basis-width': `${basisWidth}px` } as React.CSSProperties}>
        <section className="circuit-panel" aria-labelledby="circuit-title">
          <div className="panel-head">
            <div><h1 id="circuit-title">Circuit</h1><p>{circuit.wires.length} qubits <span>·</span> {circuit.operations.length} operations</p></div>
            <div className="actions">
              <label className="spacing-control">Step spacing
                <input type="range" min={44} max={160} value={stepSpacing} aria-valuetext={`${stepSpacing} pixels`}
                  onChange={event => setStepSpacing(event.currentTarget.valueAsNumber)} />
              </label>
              <button disabled={!editableCircuit} onClick={addQubit}>+ Qubit</button>
            </div>
          </div>
          <div className="palette" aria-label="Gate palette">
            {palette.map(gate => <button key={gate} className={`gate-option ${armed === gate ? 'armed' : ''}`}
              title={gate} aria-label={`Place ${gate}`} aria-pressed={armed === gate} disabled={!editableCircuit || !circuit.wires.length}
              draggable={editableCircuit && !!circuit.wires.length} onDragStart={event => startDrag(event, gate)} onDragEnd={endDrag}
              onClick={() => arm(gate)}>{label(gate)}</button>)}
          </div>
          <div className="board">
            <div className="board-scroll" ref={circuitScroll} onScroll={() => syncScroll(circuitScroll.current, shadowScroll.current)}>
              <div className="grid" style={{ width: grid.width, height: Math.max(144, 42 + circuit.wires.length * 60) }}
                onDragOver={event => {
                  const cell = dropCell(event)
                  if (!cell) { setHovered(undefined); return }
                  event.preventDefault()
                  event.dataTransfer.dropEffect = 'copy'
                  setHovered(cell)
                }}
                onDragLeave={event => {
                  if (!event.currentTarget.contains(event.relatedTarget as Node | null)) setHovered(undefined)
                }}
                onDrop={event => {
                  const cell = dropCell(event)
                  if (!cell) return
                  event.preventDefault()
                  place(cell.wire, cell.column, draggingGate.current)
                  endDrag()
                }}>
                {grid.steps.map(step => <StepHandle key={step.column} step={step}
                  active={activeColumn === step.column} onResize={resizeStep} />)}
                {circuit.wires.map((wire, row) => <div className={`wire ${targets.includes(wire) ? 'targeted' : ''}`}
                  key={wire} style={{ top: 60 + row * 60 }}>
                  <span className="basis-box" role="slider" tabIndex={0} aria-label={`Basis column width at ${wire}`}
                    aria-valuemin={62} aria-valuemax={320} aria-valuenow={basisWidth} aria-valuetext={`${basisWidth} pixels`}
                    title={`${wire}. ${basisResizeHint}`}>{wire}</span>
                  <div className="wire-line" />
                  {armed && !error && Array.from({ length: columns }, (_, column) =>
                    <button key={column} className={`wire-target ${activeColumn === column ? 'active' : ''} ${hovered?.wire === wire && activeColumn === column ? 'hovered' : ''}`}
                      style={{ left: grid.left(column), width: grid.cellWidth(column) }}
                      tabIndex={pendingColumn === undefined || pendingColumn === column ? 0 : -1}
                      aria-label={`Place gate on ${wire} at step ${column + 1}`}
                      onMouseEnter={() => setHovered({ wire, column })} onMouseLeave={() => setHovered(undefined)}
                      onClick={() => place(wire, column)} />)}
                </div>)}
                {positioned.map(({ operation, rows, min, max, column }) => {
                  const left = grid.center(column)
                  const gate = operation.gate as Gate
                  const color = operation.readout || operation.gate === 'measure' || operation.gate === 'reset' ? 'mint'
                    : operation.gate === 'barrier' ? 'neutral' : 'violet'
                  return <div key={`${operation.start}/${column}/${min}`} className={`operation ${color} ${selected === operation ? 'selected' : ''}`}>
                    {max > min && <div className="connector" style={{ left, top: 60 + min * 60, height: (max - min) * 60 }} />}
                    {rows.map((row, index) => {
                      const control = controlled.has(gate) && index < rows.length - 1
                      const symbol = control ? '●' : operation.gate === 'cx' || operation.gate === 'ccx' ? '⊕'
                        : operation.gate === 'swap' ? '×' : label(operation.gate)
                      return <button key={row} className={`placed ${control ? 'control' : ''}`}
                        disabled={!!error} style={{ left, top: 60 + row * 60, maxWidth: grid.labelWidth(column) - 3 }}
                        title={`${operation.expression} ${operation.wires.join(', ')}`}
                        aria-label={`Select ${operation.gate} on ${operation.wires.join(', ')}`}
                        onClick={() => select(operation)}>{symbol}</button>
                    })}
                  </div>
                })}
                {armed && pendingColumn !== undefined && previewTop < previewBottom &&
                  <div className="connector pending-connector" style={{ left: grid.center(pendingColumn),
                    top: 60 + previewTop * 60, height: (previewBottom - previewTop) * 60 }} />}
                {armed && pendingColumn !== undefined && ghostRows.map(row =>
                  <button key={row} className="placed pending-gate" draggable
                    style={{ left: grid.center(pendingColumn), top: 60 + row * 60 }}
                    aria-label={`Drag ${armed.toUpperCase()} marker to another qubit`}
                    title="Drag to another qubit" onDragStart={event => startDrag(event, armed)} onDragEnd={endDrag}
                    >{controlled.has(armed) ? '●' : '×'}</button>)}
              </div>
            </div>
          </div>
          <div className="inspector">
            <p className="message" aria-live="polite">{notice || (error ? 'Showing the last valid circuit.' :
              placement || (selected ? `${selected.gate.toUpperCase()} · ${selected.wires.join(', ')}${selected.bit ? ` → ${selected.bit}` : ''}` :
                linked?.mode === 'family' ? 'Edit the candidate declaration in the source editor.' :
                circuit.proofCircuit ? circuit.previewIssue ?? 'Edit the proof circuit in QSpec to change its operations.' :
                circuit.operations.some(operation => !operation.editable) ? 'Edit the visualized Gate in QSpec to change this circuit.' :
                  'Choose a gate and click a time slot, or drag a gate onto the grid.'))}</p>
            {armed && !error && <div className="actions"><button onClick={cancelPlacement}>Cancel placement</button></div>}
            {selected?.editable && linked?.mode !== 'family' && !error && <div className="actions">
              {selected.angleSpan && <form onSubmit={event => {
                event.preventDefault()
                if (!angle.trim()) { setNotice('Enter an angle expression such as pi/2.'); return }
                apply({ ...selected.angleSpan!, text: angle.trim() })
              }}><label>Angle <input value={angle} onChange={event => setAngle(event.target.value)} /></label>
                <button type="submit">Apply</button></form>}
              <button onClick={() => apply({ ...(selected.removeSpan ?? selected), text: '' })}>
                {selected.preparation ? 'Remove preparation' : 'Remove gate'}</button>
            </div>}
          </div>
        </section>
        <ShadowView key={documentId} program={circuit} layout={positioned} columns={columns} grid={grid} selected={selected}
          sourceOnly={linked?.mode === 'family'}
          resizeStep={resizeStep}
          select={select} error={!!error} notice={notice} scrollRef={shadowScroll}
          onScroll={() => syncScroll(shadowScroll.current, circuitScroll.current)}
          prepareState={prepareState} addShadow={addShadow} />
        </div>
        <div className="divider" role="separator" tabIndex={0} aria-label="Resize QSpec pane" aria-orientation="vertical"
          aria-valuemin={28} aria-valuemax={58} aria-valuenow={split}
          onKeyDown={event => {
            if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return
            event.preventDefault()
            setSplit(value => Math.max(28, Math.min(58, value + (event.key === 'ArrowLeft' ? 2 : -2))))
          }}
          onPointerDown={event => event.currentTarget.setPointerCapture(event.pointerId)}
          onPointerMove={event => {
            if (!event.currentTarget.hasPointerCapture(event.pointerId)) return
            const bounds = layout.current!.getBoundingClientRect()
            setSplit(Math.round(Math.max(28, Math.min(58, 100 * (bounds.right - event.clientX) / bounds.width))))
          }}
        />
        <section className="source-panel" aria-labelledby="source-title">
          <div className="panel-head">
            <div><h2 id="source-title">Source</h2><p>QSpec</p></div>
            <div className={`status ${error ? 'invalid' : ''}`} aria-live="polite">{error ? 'Out of sync' : 'Synced'}</div>
          </div>
          <div className="file-tab"><span aria-hidden="true">⌘</span> {fileName}</div>
          {linked && <div className="circuit-source-choice">
            <div className="actions" role="group" aria-label="Circuit source">
              <button aria-pressed={linked.mode === 'instance'} onClick={() => switchLinked('instance')}>Instance copy</button>
              <button aria-pressed={linked.mode === 'family'} onClick={() => switchLinked('family')}>Candidate source</button>
              {linked.mode === 'instance' && drafts.current.has(linked.document.id) &&
                <button onClick={regenerateInstance}>Regenerate from candidate</button>}
            </div>
            <p>{linked.mode === 'family' ? `Edits update ${linked.document.file}.` :
              'Edits stay in this instance copy.'} Preview: {linked.document.problemFile} · hidden value {linked.document.instance}</p>
          </div>}
          <div className="editor" ref={editorHost} />
          {!error && circuit.proofCircuit && <div className="proof-preview">
            <strong>Lean claim</strong>
            <span>{[
              ...circuit.proofCircuit.parameters.map(p => `all ${p.name} ≥ ${p.kind === 'size' ? 1 : 0}`),
              ...circuit.proofCircuit.oracles.filter(f => f.kind === 'input').map(f => `all oracles ${f.name}`),
            ].join(', ') || 'Fixed circuit'} · {circuit.proofCircuit.claim.text}
            {circuit.proofCircuit.assumption && ` when ${circuit.proofCircuit.assumption.text}`}</span>
            {circuit.proofCircuit.parameters.length > 0 && <form className="actions"
              key={JSON.stringify(circuit.proofCircuit.parameters)} onSubmit={event => {
                event.preventDefault()
                const data = new FormData(event.currentTarget)
                apply(circuit.proofCircuit!.parameters.map(p => ({ ...p.span, text: String(data.get(p.name)) })))
              }}>
              {circuit.proofCircuit.parameters.map(p => <label key={p.name}>{p.name} <input name={p.name} type="number"
                required step="1" min={p.kind === 'size' ? 1 : 0} defaultValue={p.preview} /></label>)}
              <button type="submit">Update preview</button>
            </form>}
            {circuit.previewIssue && <span role="status">{circuit.previewIssue}</span>}
          </div>}
          {error && <div className="diagnostic" role="status">{error}</div>}
          {!error && notice && <div className="diagnostic" role="status">{notice}</div>}
          {!error && circuit.checks.length > 0 && <div className="checks" role="status">{circuit.checks.join(' ')}</div>}
        </section>
      </main>
    </div>
  )
}

createRoot(document.getElementById('root')!).render(<App />)
