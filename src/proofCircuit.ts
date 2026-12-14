import { functionBody, Reader } from './specLanguage.ts'
import type { Expr } from './specLanguage.ts'
import { representativeOracle, tableFor, validate } from './problems.ts'
import type { Problem } from './problems.ts'
import type { Operation, Program, StateExpr } from './qspec.ts'
import type { Span } from './qasm.ts'
import { maxMatrixQubits } from './shadow.ts'
import type { Unitary } from './shadow.ts'
import { evaluateCondition, readClaimExpression, readPredicate, standardPredicates } from './proofPredicate.ts'
import type { ClaimExpression } from './proofPredicate.ts'

type Dimension = number | string
type Parameter = { name: string; kind: 'size' | 'nat'; preview: number; span: Span }
type Register = { name: string; width: Dimension; scalar: boolean; initial: 'zero' | 'uniform'; span: Span }
type OraclePreview = { kind: 'exact'; x: string; expr: Expr } | { kind: 'problem'; name: string; instance: Dimension }
type Oracle = { name: string; address: string; target: string } & (
  { kind: 'input'; preview?: OraclePreview } | { kind: 'table'; values: number[] }
)
type Step = { kind: 'H' | 'X'; target: string } | { kind: 'query'; oracle: Oracle }
  | { kind: 'shift'; control: string; target: string; by: Dimension }
export type ProofCircuit = {
  name: string; parameters: Parameter[]; registers: Register[]; oracles: Oracle[]
  steps: (Step & Span)[]; measurement: { target: string; bit: string } & Span
  claim: ClaimExpression; assumption?: ClaimExpression
}

// The proof fragment has one terminal measurement. Initializations are disjoint
// so that their product is the input state for both interpreters.
export function readProofCircuit(p: Reader): ProofCircuit {
  p.need('circuit')
  const name = p.name()
  p.need('{')
  const parameters: Parameter[] = []
  const registers: Register[] = []
  const oracles: Oracle[] = []
  const steps: ProofCircuit['steps'] = []
  const names = new Set<string>()
  const predicates = standardPredicates()
  function fresh() {
    const id = p.name()
    if (names.has(id)) p.fail(`Duplicate declaration ${id}.`)
    names.add(id)
    return id
  }
  function dimension(width = false): Dimension {
    if (/^\d+$/.test(p.word)) {
      const value = p.number()
      if (width && value === 0) p.fail('Register widths must be positive.')
      return value
    }
    const id = p.name()
    const param = parameters.find(item => item.name === id)
    if (!param || (width && param.kind !== 'size')) p.fail(`Expected a declared ${width ? 'size' : 'size or nat'} parameter.`)
    return id
  }
  function register(single = false) {
    const id = p.name()
    const reg = registers.find(item => item.name === id)
    if (!reg) return p.fail(`Unknown register ${id}.`)
    if (single && reg.width !== 1) p.fail('This operation requires a fixed one-qubit register.')
    return reg
  }
  function oracle() {
    const id = p.name()
    return oracles.find(item => item.name === id) ?? p.fail(`Unknown oracle ${id}.`)
  }
  const end = () => p.tokens[p.pos - 1].index + p.tokens[p.pos - 1][0].length
  while (['size', 'nat', 'Qubit', 'QReg', 'oracle', 'predicate'].includes(p.word)) {
    const start = p.offset
    const kind = p.name()
    if (kind === 'predicate') {
      const def = readPredicate(p)
      if (names.has(def.name)) p.fail(`Duplicate declaration ${def.name}.`)
      names.add(def.name)
      predicates.set(def.name, def)
    } else if (kind === 'size' || kind === 'nat') {
      const id = fresh()
      p.need('preview')
      const offset = p.offset
      const preview = p.number()
      if (kind === 'size' && preview < 1) p.fail('A size preview must be positive.')
      parameters.push({ name: id, kind, preview, span: { start: offset, end: end() } })
    } else if (kind === 'oracle') {
      const id = fresh()
      p.need(':')
      const input = register()
      p.need('->')
      const output = register()
      const address = input.name, target = output.name
      if (address === target) p.fail('Oracle address and target must be distinct.')
      if (p.eat('=')) {
        p.need('[')
        const values = [p.number()]
        while (p.eat(',')) values.push(p.number())
        p.need(']')
        if (typeof input.width !== 'number' || Math.log2(values.length) !== input.width)
          p.fail('An exact table must cover every address of a fixed-width register.')
        if (values.some(y => y >= 2 ** (typeof output.width === 'number' ? output.width : 1)))
          p.fail('Each table entry must fit the label register at every admissible width.')
        oracles.push({ kind: 'table', name: id, address, target, values })
      } else {
        let preview: OraclePreview | undefined
        if (p.eat('preview')) {
          if (p.eat('problem')) {
            p.need('(')
            const name = p.name()
            p.need(',')
            preview = { kind: 'problem', name, instance: dimension() }
            p.need(')')
          } else if (p.eat('residue')) {
            // Existing files use residue(k) as shorthand for (x) = x mod k.
            p.need('(')
            const modulus = p.number()
            if (!modulus) p.fail('A residue modulus must be positive.')
            p.need(')')
            preview = { kind: 'exact', x: 'x', expr: { kind: 'binary', op: 'mod',
              left: { kind: 'variable', name: 'x' }, right: { kind: 'constant', value: modulus } } }
          } else {
            p.need('(')
            const x = p.name()
            p.need(')')
            if (names.has(x)) p.fail('Choose a preview argument distinct from circuit declarations.')
            const expr = functionBody(p)
            validate(p, expr, [x, ...parameters.map(v => v.name)], new Map())
            preview = { kind: 'exact', x, expr }
          }
        }
        oracles.push({ kind: 'input', name: id, address, target, preview })
      }
    } else {
      let width: Dimension = 1
      if (kind === 'QReg') { p.need('['); width = dimension(true); p.need(']') }
      const id = fresh()
      p.need('=')
      const initial = p.name()
      if (initial !== 'zero' && initial !== 'uniform') return p.fail('Prepare zero or uniform.')
      registers.push({ name: id, width, scalar: kind === 'Qubit', initial, span: { start, end: end() } })
    }
    p.eat(';')
  }
  while (p.word === 'query' || p.word === 'apply') {
    const start = p.offset
    let step: Step
    if (p.eat('query')) {
      const f = oracle()
      p.sequence(['(', f.address, ',', f.target, ')'])
      step = { kind: 'query', oracle: f }
    } else {
      p.need('apply')
      const gate = p.name()
      if (gate === 'H' || gate === 'X') {
        p.need('to')
        step = { kind: gate, target: register(true).name }
      } else if (gate === 'ControlledShift') {
        p.need('(')
        const by = dimension()
        p.sequence([')', 'to', '('])
        const control = register(true).name
        p.need(',')
        const target = register().name
        p.need(')')
        if (control === target) p.fail('Control and shift target must be distinct.')
        step = { kind: 'shift', target, control, by }
      } else return p.fail(`Unsupported proof-circuit gate ${gate}. Choose H, X, or ControlledShift.`)
    }
    steps.push({ ...step, start, end: end() })
    p.eat(';')
  }
  const start = p.offset
  p.need('measure')
  const target = register(true).name
  p.need('->')
  const bit = fresh()
  const measurement = { start, end: end(), target, bit }
  p.eat(';')
  p.need('prove')
  const widthOf = (name: string) => registers.find(r => r.name === name)!.width
  const signatures = oracles.map(f => ({ name: f.name, input: widthOf(f.address), output: widthOf(f.target) }))
  const params = parameters.map(v => v.name)
  const claim = readClaimExpression(p, predicates, params, signatures, bit)
  const assumption = p.eat('when') ? readClaimExpression(p, predicates, params, signatures) : undefined
  p.eat(';')
  p.need('}')
  if (p.word) p.fail('Unexpected text after proof circuit.')
  return { name, parameters, registers, oracles, steps, measurement, claim, assumption }
}

export function previewCircuit(c: ProofCircuit, source: string, limit: number,
  bindings?: ReadonlyMap<string, readonly number[]>, problem?: Problem): Program {
  const parameters = new Map(c.parameters.map(p => [p.name, p.preview]))
  const value = (dim: Dimension) => typeof dim === 'number' ? dim : parameters.get(dim)!
  const count = c.registers.reduce((n, reg) => n + value(reg.width), 0)
  const blank: Program = { wires: [], bits: [], operations: [], checks: [], bindings: new Map(), declaredWires: false, proofCircuit: c }
  if (count > limit) return { ...blank, previewIssue: `Preview needs ${count} qubits (limit ${limit}). Lean export is available.` }
  const registers = new Map<string, string[]>()
  const operations: Operation[] = []
  const tables = new Map<string, readonly number[]>()
  function append(span: Span, op: Pick<Operation, 'gate' | 'wires'> & Partial<Operation>) {
    operations.push({ start: span.start, end: span.end, expression: source.slice(span.start, span.end), editable: false, ...op })
  }
  for (const reg of c.registers) {
    const arity = value(reg.width)
    const wires = reg.scalar ? [reg.name] : Array.from({ length: arity }, (_, i) => `${reg.name}[${i}]`)
    registers.set(reg.name, wires)
    const size = 2 ** arity
    const state: StateExpr = reg.initial === 'zero' ? { kind: 'ket', bits: '0'.repeat(arity), arity }
      : { kind: 'amplitudes', arity, entries: Array.from({ length: size }, () => [1 / Math.sqrt(size), 0]) }
    append(reg.span, { gate: 'prep', wires, preparation: state })
  }
  for (const f of c.oracles) {
    const address = registers.get(f.address)!
    const target = registers.get(f.target)!
    const size = 2 ** address.length, labels = 2 ** target.length
    let values = f.kind === 'table' ? f.values : bindings?.get(f.name)
    if (!values && f.kind === 'input') {
      const preview = f.preview
      if (!preview) return { ...blank, previewIssue: `Supply a preview for oracle ${f.name}, for example preview (x) = x mod 2.` }
      try {
        if (preview.kind === 'problem') {
          if (problem?.name !== preview.name) return { ...blank, previewIssue: `Open or select ${preview.name} in Candidates to preview oracle ${f.name}.` }
          values = representativeOracle(problem, value(preview.instance))
        } else {
          values = tableFor(preview, parameters, size, labels, new Map(), { left: 5_000_000 })
        }
      } catch (issue) {
        return { ...blank, previewIssue: `Preview for ${f.name}: ${issue instanceof Error ? issue.message : issue}` }
      }
    }
    if (!values || values.length !== size) return { ...blank, previewIssue: `Oracle ${f.name} needs ${size} preview entries for this address width.` }
    if (!values.every(y => Number.isSafeInteger(y) && y >= 0 && y < labels)) return { ...blank, previewIssue: `Preview labels for ${f.name} must fit in 0..${labels - 1}.` }
    tables.set(f.name, values)
  }
  for (const op of c.steps) {
    if (op.kind === 'query') {
      const f = op.oracle
      const address = registers.get(f.address)!
      const target = registers.get(f.target)!
      append(op, { gate: 'query', wires: [...address, ...target], query: { oracle: f.name, address, target, values: tables.get(f.name)! } })
    } else if (op.kind === 'shift') {
      const target = registers.get(op.target)!
      if (target.length + 1 > maxMatrixQubits) return { ...blank, previewIssue: `Controlled shift exceeds the ${maxMatrixQubits}-qubit preview operator limit.` }
      const size = 2 ** target.length
      const by = value(op.by) % size
      const unitary: Unitary = { kind: 'control', arity: target.length + 1,
        inner: { kind: 'basis', arity: target.length, outputs: Array.from({ length: size }, (_, x) => (x + by) % size),
          description: `Cyclic shift by ${by}` } }
      append(op, { gate: 'ControlledShift', wires: [...registers.get(op.control)!, ...target], unitary })
    } else {
      const gate = op.kind.toLowerCase()
      append(op, { gate, wires: registers.get(op.target)!, unitary: { kind: 'primitive', name: gate, arity: 1 } })
    }
  }
  append(c.measurement, { gate: 'measure', wires: registers.get(c.measurement.target)!, bit: c.measurement.bit })
  const checks: string[] = []
  if (c.assumption) {
    try {
      const holds = evaluateCondition(c.assumption.formula, parameters, tables)
      checks.push(`Preview assumption ${c.assumption.text} is ${holds ? 'true' : 'false'}.`)
    } catch (error) {
      checks.push(error instanceof Error ? error.message : String(error))
    }
  }
  return { wires: [...registers.values()].flat(), bits: [c.measurement.bit], bindings: new Map(), checks,
    declaredWires: true, operations, proofCircuit: c }
}
