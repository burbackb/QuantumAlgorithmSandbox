import { evaluateState, maxStateQubits } from './qspec.ts'
import type { Operation, Program } from './qspec.ts'
import type { layoutCircuit } from './qasm.ts'
import { add, applyLocal, applyOracle, conjugate, epsilon, gateShadow, magnitude, multiply, one, scale, toMatrix, zero } from './shadow.ts'
import type { Complex, Matrix, RuleSource, Unitary } from './shadow.ts'

type Block = { wires: string[]; state?: Complex[]; reason?: string }
export type Contribution = { input: number; output: number; value: Complex; source?: RuleSource }
type Readout = { value: number; probability: number }
type Transition = Block & { operation: Operation; terms: Contribution[]; matrix?: Matrix; readout?: Readout
  equationFor?: (output: number) => RuleSource }

// Convert a basis index in one wire order to the index on an ordered subset.
function indexOn(index: number, shifts: number[]) {
  return shifts.reduce((bits, shift) => (bits << 1) | ((index >> shift) & 1), 0)
}
const shiftsFor = (order: string[], wires: string[]) => wires.map(wire => order.length - 1 - order.indexOf(wire))

function appliedRule(operator: Unitary, wires: string[]): { rule: Extract<Unitary, { kind: 'amplitude-rule' }>; wires: string[] } | undefined {
  if (operator.kind === 'gate-shadow') return appliedRule(gateShadow(operator.gate), wires)
  if (operator.kind === 'local') return appliedRule(operator.inner, operator.wires.map(i => wires[i]))
  if (operator.kind === 'amplitude-rule') return { rule: operator, wires }
}

function product(blocks: Block[], wires: string[]): Block {
  if (wires.length > maxStateQubits) return { wires, reason: `Amplitude enumeration supports up to ${maxStateQubits} prepared qubits.` }
  const missing = blocks.find(block => !block.state)
  if (missing) return { wires, reason: missing.reason }
  if (blocks.length === 1 && blocks[0].wires.every((wire, i) => wire === wires[i])) return blocks[0]
  const factors = blocks.map(block => ({ amplitudes: block.state!, shifts: shiftsFor(wires, block.wires) }))
  const state = Array.from({ length: 2 ** wires.length }, (_, index) => factors.reduce(
    (value, factor) => multiply(value, factor.amplitudes[indexOn(index, factor.shifts)]), one))
  return { wires, state }
}

// Discard overwritten wires. The remaining pure state exists exactly when
// the slices indexed by the discarded wires are proportional.
function remainder(block: Block, discarded: string[]): Block | undefined {
  const wires = block.wires.filter(wire => !discarded.includes(wire))
  if (!wires.length) return
  if (!block.state) return { wires, reason: block.reason }
  const keep = shiftsFor(block.wires, wires)
  const drop = shiftsFor(block.wires, discarded.filter(wire => block.wires.includes(wire)))
  const slices = Array.from({ length: 2 ** drop.length }, () => Array<Complex>(2 ** keep.length))
  block.state.forEach((value, index) => { slices[indexOn(index, drop)][indexOn(index, keep)] = value })
  const norms = slices.map(slice => Math.sqrt(slice.reduce((sum, a) => sum + magnitude(a) ** 2, 0)))
  const largest = Math.max(...norms)
  const state = slices[norms.indexOf(largest)].map(a => scale(a, 1 / largest))
  for (const slice of slices) {
    const factor = state.reduce((sum, a, i) => add(sum, multiply(conjugate(a), slice[i])), zero)
    if (slice.some((a, i) => magnitude(add(a, scale(multiply(factor, state[i]), -1))) > epsilon)) {
      return { wires, reason: 'Replacing part of an entangled state leaves a mixed state on the remaining wires.' }
    }
  }
  return { wires, state }
}

function measure(state: Complex[], shifts: number[], random: () => number) {
  const weights = Array<number>(2 ** shifts.length).fill(0)
  state.forEach(([re, im], i) => { weights[indexOn(i, shifts)] += re * re + im * im })
  const total = weights.reduce((a, b) => a + b, 0)
  let draw = random() * total
  let value = 0
  for (let i = 0; i < weights.length; i++) {
    if (weights[i] > 0) value = i
    draw -= weights[i]
    if (draw < 0) break
  }
  const factor = 1 / Math.sqrt(weights[value])
  return {
    readout: { value, probability: weights[value] / total },
    state: state.map((a, i) => indexOn(i, shifts) === value ? scale(a, factor) : zero),
  }
}

export function buildTrace(program: Program, layout: ReturnType<typeof layoutCircuit<Operation>>, random = Math.random) {
  const snapshots = new Map<number, Transition>()
  const transitions = new Map<Operation, Transition>()
  let blocks: Block[] = []
  let before: Block = { wires: [] }
  for (const step of layout) {
    const { operation, column } = step
    const { wires } = operation
    const touched = blocks.filter(block => block.wires.some(wire => wires.includes(wire)))
    const others = blocks.filter(block => !touched.includes(block))
    const terms: Contribution[] = []
    let matrix: Matrix | undefined
    let readout: Readout | undefined
    let equationFor: Transition['equationFor']
    if (operation.preparation || operation.gate === 'reset') {
      const rest = touched.flatMap(block => remainder(block, wires) ?? [])
      const state = operation.preparation
        ? wires.length <= maxStateQubits ? evaluateState(operation.preparation) : undefined
        : [one, zero]
      blocks = [...others, ...rest, { wires, state }]
    } else if (operation.unitary || operation.query || operation.readout || operation.gate === 'measure') {
      const order = program.wires.filter(wire => touched.some(block => block.wires.includes(wire)))
      const joint = product(touched, order)
      let state: Complex[] | undefined
      let reason = joint.reason
      if (operation.query) {
        const { address, target, values } = operation.query
        if (joint.state) state = applyOracle(joint.state, shiftsFor(order, address), shiftsFor(order, target), values)
        if (before.state) applyOracle(before.state, shiftsFor(before.wires, address), shiftsFor(before.wires, target), values,
          (input, output, value) => terms.push({ input, output, value }))
      } else if (operation.unitary) {
        try {
          matrix = toMatrix(operation.unitary)
          if (joint.state) state = applyLocal(joint.state, matrix, wires.map(w => order.indexOf(w)), order.length)
          if (before.state) {
            const applied = appliedRule(operation.unitary, wires)
            const operandWires = applied?.wires ?? wires
            if (applied) {
              const shifts = shiftsFor(before.wires, operandWires)
              equationFor = output => applied.rule.rows[indexOn(output, shifts)].source
            }
            applyLocal(before.state, applied?.rule.values ?? matrix, operandWires.map(w => before.wires.indexOf(w)), before.wires.length,
              (output, input, value, source) => terms.push({ output, input, value, source }), applied?.rule.rows)
          }
        } catch (issue) { reason = issue instanceof Error ? issue.message : 'This operation is symbolic.' }
      } else if (joint.state) {
        const measured = measure(joint.state, shiftsFor(order, wires), random)
        readout = measured.readout
        state = measured.state
      } else reason ??= 'A numerical state is unavailable for this measurement.'
      blocks = [...others, { wires: order, state, reason }]
    }
    const order = program.wires.filter(wire => blocks.some(block => block.wires.includes(wire)))
    before = order.length ? product(blocks, order) : { wires: [] }
    if (readout && before.state) before.state.forEach((value, index) => {
      if (magnitude(value) > epsilon) terms.push({ input: index, output: index, value })
    })
    const transition = { ...before, operation, matrix, terms, readout, equationFor }
    transitions.set(operation, transition)
    snapshots.set(column, transition)
  }
  return { snapshots, transitions }
}
