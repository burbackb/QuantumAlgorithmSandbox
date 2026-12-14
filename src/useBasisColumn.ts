import { useRef, useState } from 'react'
import type { HTMLAttributes, PointerEvent } from 'react'
import { defaultBasisWidth } from './timeGrid'

export const basisResizeHint = 'Drag left or right, or use the arrow keys, to resize the basis column.'
const clampWidth = (width: number) => Math.max(62, Math.min(320, Math.round(width)))
const isLabel = (target: EventTarget) => target instanceof Element && target.closest('.basis-box')

export function useBasisColumn() {
  const [basisWidth, setWidth] = useState(defaultBasisWidth)
  const drag = useRef<{ id: number; x: number; width: number } | null>(null)
  const moved = useRef(false)
  function finish(event: PointerEvent) {
    if (drag.current?.id === event.pointerId) drag.current = null
  }
  const handlers: HTMLAttributes<HTMLDivElement> = {
    onPointerDown(event) {
      if (!event.isPrimary || event.button !== 0) return
      moved.current = false
      const label = isLabel(event.target)
      if (!label) return
      drag.current = { id: event.pointerId, x: event.clientX, width: basisWidth }
      label.setPointerCapture(event.pointerId)
    },
    onPointerMove(event) {
      const start = drag.current
      if (!start || start.id !== event.pointerId) return
      const delta = event.clientX - start.x
      if (!moved.current) {
        if (Math.abs(delta) < 3) return
        // A shrinking group can remove the original row during the drag.
        event.currentTarget.setPointerCapture(event.pointerId)
        moved.current = true
      }
      setWidth(clampWidth(start.width + delta))
    },
    onPointerUp: finish,
    onPointerCancel: finish,
    onLostPointerCapture(event) {
      if (event.target === event.currentTarget) finish(event)
    },
    onClickCapture(event) {
      if (moved.current && event.detail !== 0) event.stopPropagation()
    },
    onKeyDown(event) {
      if (!isLabel(event.target) || (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight')) return
      event.preventDefault()
      setWidth(width => clampWidth(width + (event.key === 'ArrowLeft' ? -12 : 12)))
    },
  }
  return { basisWidth, handlers }
}
