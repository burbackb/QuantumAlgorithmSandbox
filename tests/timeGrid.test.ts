import assert from 'node:assert/strict'
import { test } from 'node:test'
import { defaultBasisWidth, groupedPrefixLength, timeGrid } from '../src/timeGrid.ts'
import { basisKet } from '../src/shadow.ts'

test('widening the basis column shifts every step and drop target by the same amount', () => {
  const offsets = { 0: 15, 2: 39 }
  const before = timeGrid(5, 64, offsets, 100)
  const after = timeGrid(5, 64, offsets, 180)
  assert.equal(after.width, before.width + 80)
  for (const step of before.steps) {
    assert.equal(after.center(step.column), step.x + 80)
    assert.equal(after.left(step.column), before.left(step.column) + 80)
    assert.equal(after.columnAt(step.x + 80), step.column)
    assert.equal(after.cellWidth(step.column), before.cellWidth(step.column))
  }
})

test('basis kets preserve trace bit order and show each register in grouped and full lanes', () => {
  const wires = ['a[0]', 'a[1]', 'a[2]', 'a[3]', 'b[0]', 'b[1]', 'b[2]']
  assert.equal(basisKet(0, wires), '|0000⟩|000⟩')
  assert.equal(basisKet(0b1011001, wires), '|1011⟩|001⟩')
  assert.equal(basisKet(0b10, wires, 2), '|10…⟩|…⟩')
  assert.equal(basisKet(0b10, ['flag', 'b[1]', 'b[2]'], 2), '|1⟩|0…⟩')
  assert.equal(basisKet(2, ['a[1]', 'a[3]']), '|10⟩')
})

test('widening grouped probabilities reveals bits up to the full register-separated basis', () => {
  const wires = ['a[0]', 'a[1]', 'a[2]', 'a[3]', 'b[0]', 'b[1]', 'b[2]']
  const label = (width: number) => basisKet(0, wires, groupedPrefixLength(wires.length, width))
  assert.equal(label(defaultBasisWidth), '|00…⟩|…⟩')
  assert.equal(label(defaultBasisWidth + 36), '|0000⟩|0…⟩')
  assert.equal(label(320), '|0000⟩|000⟩')
  assert.equal(groupedPrefixLength(7, 62), 1)
})

test('resizing one gap translates later steps and preserves their individual spacing', () => {
  const offsets = { 1: 80, 3: -12 }
  const grid = timeGrid(5, 64, offsets)
  assert.deepEqual(grid.steps.map(step => step.x), [106, 250, 314, 366, 430])
  const wider = timeGrid(5, 80, offsets)
  assert.deepEqual(wider.steps.map(step => step.gap), [41, 160, 80, 68, 80])
})

test('drop targets meet at the midpoints between steps after resizing', () => {
  const grid = timeGrid(5, 64, { 0: 17, 2: 123, 3: -200 })
  assert.equal(grid.center(-1), 73)
  assert.equal(grid.center(0), 123)
  assert.equal(grid.steps[3].gap, 44)
  for (const { column, x } of grid.steps) {
    const left = grid.left(column)
    if (column > 0) assert.equal(left, (grid.center(column - 1) + x) / 2)
    assert.equal(grid.columnAt(left), column)
    assert.equal(grid.columnAt(x), column)
    assert.equal(grid.columnAt(left + grid.cellWidth(column) - 0.1), column)
  }
  assert.equal(grid.columnAt(grid.left(0) - 1), -1)
  assert.equal(grid.columnAt(grid.width), -1)
})
