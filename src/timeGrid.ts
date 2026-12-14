export const defaultBasisWidth = 112

// The default grouped view has four lanes. Each extra prefix bit splits
// every current probability group into two children.
export function groupedPrefixLength(qubits: number, basisWidth: number) {
  return Math.min(qubits, Math.max(1, 2 + Math.trunc((basisWidth - defaultBasisWidth) / 12)))
}

export function timeGrid(columns: number, spacing: number, offsets: Readonly<Record<number, number>>, basisWidth = 62) {
  const inputX = 11 + basisWidth
  const firstGap = Math.max(33, 1 + spacing / 2)
  let x = inputX
  const steps = Array.from({ length: columns }, (_, column) => {
    const baseGap = column === 0 ? firstGap : spacing
    const minGap = column === 0 ? 33 : 44
    const gap = Math.max(minGap, baseGap + (offsets[column] ?? 0))
    x += gap
    return { column, x, gap, baseGap, minGap }
  })
  const width = x + spacing / 2
  const boundaries = steps.map((step, i) => i === 0
    ? inputX + firstGap - spacing / 2
    : (steps[i - 1].x + step.x) / 2)
  boundaries.push(width)
  const labelWidth = (column: number) => 2 * Math.min(
    steps[column].x - boundaries[column], boundaries[column + 1] - steps[column].x)
  return {
    width, steps, labelWidth, basisWidth,
    center: (column: number) => column < 0 ? inputX : steps[column].x,
    left: (column: number) => boundaries[column],
    cellWidth: (column: number) => boundaries[column + 1] - boundaries[column],
    columnAt: (x: number) => steps.findIndex(({ column }) => x >= boundaries[column] && x < boundaries[column + 1]),
  }
}

export type TimeStep = ReturnType<typeof timeGrid>['steps'][number]
