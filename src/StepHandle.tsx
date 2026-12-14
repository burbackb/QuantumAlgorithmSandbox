import { useRef } from 'react'
import type { TimeStep } from './timeGrid'

type Props = {
  step: TimeStep
  active: boolean
  onResize: (step: TimeStep, gap: number) => void
  onInspect?: () => void
}

export function StepHandle({ step, active, onResize, onInspect }: Props) {
  const drag = useRef<{ id: number; startX: number; gap: number; grid: HTMLElement } | null>(null)
  const moved = useRef(false)
  const name = `Step ${step.column + 1}`
  const hint = 'Drag or use the left and right arrow keys to adjust spacing.'

  return <button type="button" className={`step step-handle ${active ? 'active' : ''}`} style={{ left: step.x }}
    aria-label={onInspect ? `Inspect shadow step ${step.column + 1}` : `Adjust spacing for step ${step.column + 1}`}
    title={`${name}. ${hint}`} aria-description={hint}
    onPointerDown={event => {
      if (!event.isPrimary || event.button !== 0 || drag.current) return
      const grid = event.currentTarget.offsetParent as HTMLElement
      drag.current = { id: event.pointerId, grid, startX: event.clientX - grid.getBoundingClientRect().left, gap: step.gap }
      moved.current = false
      event.currentTarget.setPointerCapture(event.pointerId)
    }}
    onPointerMove={event => {
      const start = drag.current
      if (!start || start.id !== event.pointerId) return
      const delta = event.clientX - start.grid.getBoundingClientRect().left - start.startX
      if (!moved.current && Math.abs(delta) < 3) return
      moved.current = true
      onResize(step, start.gap + delta)
    }}
    onLostPointerCapture={event => { if (drag.current?.id === event.pointerId) drag.current = null }}
    onClick={event => { if (event.detail === 0 || !moved.current) onInspect?.() }}
    onKeyDown={event => {
      if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return
      event.preventDefault()
      onResize(step, step.gap + (event.key === 'ArrowLeft' ? -8 : 8))
    }}>{step.column + 1}</button>
}
