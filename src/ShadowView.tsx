import { useMemo, useState } from 'react'
import { layoutCircuit } from './qasm'
import { maxStateQubits } from './qspec'
import type { Operation, Program, ViewMode } from './qspec'
import { basisKet, describeUnitary, epsilon, formatComplex, magnitude } from './shadow'
import type { Complex, RuleSource } from './shadow'
import type { Contribution } from './trace'
import type { timeGrid, TimeStep } from './timeGrid'
import { groupedPrefixLength } from './timeGrid'
import { basisResizeHint } from './useBasisColumn'
import { buildTrace } from './trace'
import { StepHandle } from './StepHandle'

type Positioned = ReturnType<typeof layoutCircuit<Operation>>
const maxUnfilteredEdges = 1024

function Phasor({ value }: { value: Complex }) {
  const extent = magnitude(value)
  const angle = Math.atan2(value[1], value[0])
  return <span className="phasor" title={formatComplex(value)} aria-label={formatComplex(value)}>
    <span className="phasor-axis" />
    {extent > epsilon && <span className="phasor-arrow" style={{
      width: Math.max(2, Math.min(16, extent * 16)),
      transform: `rotate(${-angle}rad)`,
      color: `hsl(${(210 - angle * 180 / Math.PI + 360) % 360} 85% 72%)`,
    }} />}
  </span>
}

export function ShadowView({ program, layout, columns, grid, resizeStep, selected, select, scrollRef, onScroll, error, notice, prepareState, addShadow, sourceOnly }:
  { program: Program; layout: Positioned; columns: number; grid: ReturnType<typeof timeGrid>; selected?: Operation
    resizeStep: (step: TimeStep, gap: number) => void
    select: (operation: Operation, source?: RuleSource) => void; scrollRef: React.RefObject<HTMLDivElement | null>
    onScroll: () => void; error: boolean; notice: string; sourceOnly?: boolean; prepareState: (expression: string, wires: string[], column: number) => boolean
    addShadow: (name: string, expression: string, wires: string[], column: number) => boolean }) {
  const [modeOverride, setMode] = useState<ViewMode>()
  const [lane, setLane] = useState<{ row: number; bits: number }>()
  const [editing, setEditing] = useState<'prep' | 'gate'>()
  const [stateExpression, setStateExpression] = useState('')
  const [gateName, setGateName] = useState('ShadowGate')
  const [operator, setOperator] = useState('Matrix([[1, 0], [0, i]])')
  const [wires, setWires] = useState<string[]>([])
  const [step, setStep] = useState<number>()
  const [shot, setShot] = useState(0)
  const trace = useMemo(() => buildTrace(program, layout), [program, layout, shot])
  const last = layout.at(-1)
  const lastWidth = last ? trace.transitions.get(last.operation)!.wires.length : 0
  const mode = modeOverride ?? program.mode ?? (lastWidth > 4 ? 'aggregated' : 'enumerated')
  const active = layout.find(entry => entry.operation === selected) ?? last
  const transition = active && trace.transitions.get(active.operation)
  const basisWires = transition?.wires ?? []
  const n = basisWires.length
  const renderedMode = n > maxStateQubits ? 'symbolic' : mode
  const { width, center: xFor } = grid
  const groupBits = groupedPrefixLength(n, grid.basisWidth)
  const laneBits = renderedMode === 'aggregated' ? groupBits : n
  const laneCount = n ? (renderedMode === 'enumerated' ? 2 ** n : renderedMode === 'aggregated' ? 2 ** groupBits : 0) : 0
  const visibleLane = lane?.bits === laneBits && lane.row < laneCount ? lane.row : undefined
  const equation = renderedMode === 'enumerated' && visibleLane !== undefined ? transition?.equationFor?.(visibleLane) : undefined
  const operationsPerColumn = new Map<number, number>()
  const symbolicRows = layout.map(({ column }) => {
    const row = operationsPerColumn.get(column) ?? 0
    operationsPerColumn.set(column, row + 1)
    return row
  })
  const measurementsPerColumn = new Map<number, number>()
  const measurements = layout.flatMap(({ operation, column }, index) => {
    if (operation.gate !== 'measure' && !operation.readout) return []
    const row = measurementsPerColumn.get(column) ?? 0
    measurementsPerColumn.set(column, row + 1)
    return [{ operation, column, row, index, readout: trace.transitions.get(operation)?.readout }]
  })
  const firstLaneY = 48 + 28 * Math.max(0, ...measurementsPerColumn.values())
  const yFor = (row: number) => firstLaneY + row * 35
  const height = renderedMode === 'symbolic' ? Math.max(106, 70 + 34 * Math.max(0, ...symbolicRows))
    : Math.max(106, yFor(laneCount) + 4)
  const snapshotAt = (column: number) => active?.column === column ? transition : trace.snapshots.get(column)
  const availableColumns = [...trace.snapshots.keys()].filter(column => snapshotAt(column)?.wires.length === n)
  const previousColumn = active ? availableColumns[availableColumns.indexOf(active.column) - 1] ?? -1 : -1
  const termsByOutput = new Map<number, Contribution[]>()
  for (const term of transition?.terms ?? []) {
    const terms = termsByOutput.get(term.output)
    if (terms) terms.push(term)
    else termsByOutput.set(term.output, [term])
  }
  const contributions = visibleLane === undefined ? [] : termsByOutput.get(visibleLane) ?? []
  const needsLane = visibleLane === undefined && (transition?.terms.length ?? 0) > maxUnfilteredEdges
  const edges = visibleLane === undefined ? transition?.terms : contributions
  function interference(output: number) {
    const terms = termsByOutput.get(output)
    if (!transition?.state || !terms || terms.length < 2) return 'flow'
    const result = magnitude(transition.state[output])
    if (result <= epsilon) return 'cancel'
    return result + epsilon < terms.reduce((sum, term) => sum + magnitude(term.value), 0) ? 'partial' : 'constructive'
  }
  const selectColumn = (column: number) => {
    const entry = layout.filter(candidate => candidate.column === column).at(-1)
    if (entry) select(entry.operation)
  }
  const editableGates = !sourceOnly && !error && program.declaredWires && program.operations.every(operation => operation.editable)

  return <section className="shadow-panel" aria-labelledby="shadow-title">
    <div className="panel-head">
      <div><h2 id="shadow-title">Shadow</h2><p>{n
        ? `Basis order: ${transition!.wires.join(', ')} (most significant first)`
        : 'Prepare qubits to see their amplitudes.'}</p></div>
      <div className="actions">
        {measurements.some(m => m.readout) && <button onClick={() => setShot(value => value + 1)}>Sample again</button>}
        <select aria-label="Shadow view mode" value={renderedMode} onChange={event => setMode(event.target.value as ViewMode)}>
          <option value="enumerated" disabled={n > maxStateQubits}>Amplitude lanes</option>
          <option value="aggregated" disabled={n > maxStateQubits}>Grouped probabilities</option>
          <option value="symbolic">Symbolic rules</option>
        </select>
        <button disabled={!editableGates} onClick={() => {
          setStateExpression('')
          setWires([])
          setStep(undefined)
          setEditing(editing === 'prep' ? undefined : 'prep')
        }}>Prepare qubits</button>
        <button disabled={!editableGates} onClick={() => {
          setWires([])
          setStep(undefined)
          setEditing(editing === 'gate' ? undefined : 'gate')
        }}>Add shadow gate</button>
      </div>
    </div>
    {editing && !error && <div className="shadow-form">
      <form onSubmit={event => {
        event.preventDefault()
        const column = step ?? (last?.column ?? -1) + 1
        const placed = editing === 'prep' ? prepareState(stateExpression, wires, column)
          : addShadow(gateName, operator, wires, column)
        if (placed) setEditing(undefined)
      }}>
        {editing === 'gate' && <label>Gate name <input required pattern="[A-Za-z_][A-Za-z0-9_]*" value={gateName} onChange={event => setGateName(event.target.value)} /></label>}
        <label>Step <input required type="number" min={1} max={columns} value={(step ?? Math.max(0, (layout.at(-1)?.column ?? -1) + 1)) + 1}
          onChange={event => setStep(Number(event.target.value) - 1)} /></label>
        <label className="shadow-expression">{editing === 'prep' ? 'State expression' : 'Unitary expression'}
          <textarea required rows={2} value={editing === 'prep' ? stateExpression : operator}
            placeholder={editing === 'prep' ? '|0>' : undefined}
            onChange={event => editing === 'prep' ? setStateExpression(event.target.value) : setOperator(event.target.value)} />
        </label>
        <div className="shadow-wire-choice" aria-label="Ordered operands">
          {program.wires.map(wire => <button key={wire} type="button" aria-pressed={wires.includes(wire)}
            onClick={() => setWires(current => current.includes(wire) ? current.filter(value => value !== wire) : [...current, wire])}>
            {wires.includes(wire) && `${wires.indexOf(wire) + 1}. `}{wire}
          </button>)}
        </div>
        <button type="submit" disabled={!wires.length}>{editing === 'prep' ? 'Prepare' : 'Place gate'}</button>
        <button type="button" onClick={() => setEditing(undefined)}>Cancel</button>
      </form>
      {notice && <p className="message" role="status">{notice}</p>}
    </div>}
    <div className="board shadow-board">
      <div className="board-scroll shadow-scroll" ref={scrollRef} onScroll={onScroll}>
        <div className="grid shadow-grid" style={{ width, height }}>
          {grid.steps.map(step => <StepHandle key={step.column} step={step} active={active?.column === step.column}
            onResize={resizeStep} onInspect={() => selectColumn(step.column)} />)}
          {measurements.map(({ operation, column, row, index, readout }) => {
            const name = operation.readout ?? operation.bit ?? operation.wires[0]
            const result = readout ? `${name} = ${readout.value} (${(100 * readout.probability).toFixed(2)}%)` : `${name}: result unavailable`
            return <button type="button" key={index} className="measurement-result" title={result} aria-label={result}
              style={{ left: xFor(column), maxWidth: grid.labelWidth(column) - 3,
                top: renderedMode === 'symbolic' ? 37 + symbolicRows[index] * 34 : 33 + row * 28 }}
              onClick={() => select(operation)}><span>{name}</span><b>{readout?.value ?? '?'}</b></button>
          })}
          {Array.from({ length: laneCount }, (_, row) => {
            const ket = basisKet(row, basisWires, laneBits)
            return <div className="amplitude-wire" key={row} style={{ top: yFor(row) }}>
              <button className="amplitude-label basis-box" title={`${ket}. ${basisResizeHint}`} aria-pressed={visibleLane === row} onClick={() => {
                setLane(visibleLane === row ? undefined : { row, bits: laneBits })
                if (visibleLane !== row && renderedMode === 'enumerated' && active && transition?.equationFor) {
                  select(active.operation, transition.equationFor(row))
                }
              }}>{ket}</button>
              <span className="amplitude-line" />
            </div>
          })}
          {renderedMode === 'enumerated' && active && previousColumn >= 0 && edges?.length && !needsLane ? <svg className="shadow-edges" width={width} height={height} aria-hidden="true">
            {edges.map((term, i) => {
              const { input, output, value } = term
              const endX = xFor(active.column)
              const startX = xFor(previousColumn)
              return <path key={i} className={interference(output)} data-rule-term={term.source?.text}
                onClick={term.source ? () => { setLane({ row: output, bits: n }); select(active.operation, term.source) } : undefined}
                d={`M ${startX},${yFor(input)} C ${(startX + endX) / 2},${yFor(input)} ${(startX + endX) / 2},${yFor(output)} ${endX},${yFor(output)}`}
                style={{ opacity: Math.max(.35, magnitude(value)) }} />
            })}
          </svg> : null}
          {laneCount > 0 && availableColumns.flatMap(column => {
            const state = snapshotAt(column)?.state
            if (!state) return []
            return Array.from({ length: laneCount }, (_, row) => {
              const groupSize = 2 ** (n - groupBits)
              const value = renderedMode === 'aggregated' ? state.slice(row * groupSize, (row + 1) * groupSize)
                .reduce((p, coefficient) => p + magnitude(coefficient) ** 2, 0) : 0
              return <div key={`${column}/${row}`} className="amplitude-node"
                style={{ left: xFor(column), top: yFor(row) }}>
                {renderedMode === 'enumerated' ? <Phasor value={state[row]} />
                  : <span className="probability" title={`${(value * 100).toFixed(2)}%`}>{Math.round(value * 100)}%</span>}
              </div>
            })
          })}
          {renderedMode === 'symbolic' && <div className="symbolic-track">
            {layout.map(({ operation, column }, index) => operation.gate !== 'measure' && !operation.readout && <button key={index} type="button"
              className={active?.operation === operation ? 'active' : ''}
              style={{ left: xFor(column), top: 37 + symbolicRows[index] * 34, maxWidth: grid.labelWidth(column) - 4 }}
              onClick={() => select(operation)} title={operation.expression}>{operation.gate}</button>)}
          </div>}
        </div>
      </div>
    </div>
    <div className="shadow-inspector">
      {active ? <>
        <div className="shadow-detail">
          <strong>Step {active.column + 1} · {active.operation.expression}{active.operation.gate === 'measure' && ` ${active.operation.wires[0]}`}</strong>
          <code>{active.operation.unitary ? describeUnitary(active.operation.unitary) :
            active.operation.preparation || active.operation.gate === 'reset' ? `Prepare ${active.operation.wires.join(', ')}` :
            active.operation.gate === 'barrier' ? 'Amplitudes pass through unchanged.' :
            active.operation.query ? `XOR ${active.operation.query.oracle}(address) into the target register.` :
            transition?.readout ? `${active.operation.readout ?? active.operation.bit ?? active.operation.wires[0]} = ${transition.readout.value} · ${(transition.readout.probability * 100).toFixed(2)}% probability given earlier results` :
            transition?.reason}</code>
        </div>
        {transition?.reason && active.operation.gate !== 'measure' && <p className="message">{transition.reason}</p>}
        {renderedMode === 'enumerated' && transition?.state && <>
          {needsLane && <p className="message">Select an output lane to see its interference paths.</p>}
          <p className="message shadow-key"><span className="constructive">Constructive</span>
            <span className="partial">Partial cancellation</span><span className="cancel">Exact cancellation</span></p>
          {visibleLane !== undefined && <p className="shadow-sum">
            {basisKet(visibleLane, basisWires)} {contributions.length ? <> receives {contributions.map(term =>
              `${formatComplex(term.value)} from ${basisKet(term.input, basisWires)}`).join(' + ')} = </> : <> = </>}
            {formatComplex(transition.state[visibleLane])}
          </p>}
          {equation && <div className="rule-detail"><code>{equation.text}</code>
            <div className="actions">{contributions.map((term, i) => term.source && <button key={i}
              title="Show this term in the source editor" onClick={() => select(active.operation, term.source)}>
              {term.source.text} · {basisKet(term.input, basisWires)} · {formatComplex(term.value)}
            </button>)}</div>
          </div>}
        </>}
        {transition?.matrix && transition.matrix.length <= 8 && <details className="shadow-matrix">
          <summary>Local unitary matrix</summary>
          <table aria-label="Local unitary matrix"><tbody>{transition.matrix.map((row, i) =>
            <tr key={i}>{row.map((entry, j) => <td key={j}>{formatComplex(entry)}</td>)}</tr>)}</tbody></table>
        </details>}
      </> : <p className="message">{program.wires.length ? 'Prepare one or more qubits to start the amplitude trace.' : 'Declare qubits to start a circuit.'}</p>}
      
    </div>
  </section>
}
