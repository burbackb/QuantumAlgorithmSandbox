import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { parseQSpec, QSpecError } from '../src/qspec.ts'
import { exportLean } from '../src/leanExport.ts'
import { layoutCircuit } from '../src/qasm.ts'
import { buildTrace } from '../src/trace.ts'
import { parseProblem, representativeOracle } from '../src/problems.ts'

const family = readFileSync(new URL('../examples/shift-witness-family.qspec', import.meta.url), 'utf8')
const previewSpec = 'preview (x) = x mod 4'
const fixed = family.replace('size n preview 3', '').replace('nat d preview 4', '')
  .replace('QReg[n]', 'QReg[3]').replace('ControlledShift(d)', 'ControlledShift(4)')
  .replace(previewSpec, '= [0,1,2,3,0,1,2,3]').replace(' when period(f, d)', '')
const lean = (s: string) => exportLean(parseQSpec(s).proofCircuit!)

function probability(source: string) {
  const program = parseQSpec(source)
  const trace = buildTrace(program, layoutCircuit(program), () => 0)
  const before = trace.transitions.get(program.operations.at(-2)!)!
  const bit = program.operations.at(-1)!.wires[0]
  const shift = before.wires.length - 1 - before.wires.indexOf(bit)
  return before.state!.reduce((p, [re, im], i) => p + ((i >> shift) & 1) * (re * re + im * im), 0)
}

test('preview parameters specialize the executed operations but never specialize the exported theorem', () => {
  const alternate = family.replace('n preview 3', 'n preview 2').replace('d preview 4', 'd preview 2')
  assert.equal(lean(family), lean(alternate))
  assert.ok(probability(family) < 1e-12)
  assert.ok(Math.abs(probability(alternate) - 0.5) < 1e-12)
  assert.equal(probability(fixed), 0)
  assert.match(lean(family), /\(p_n : Nat\).*\(p_d : Nat\).*\(f_f : BitVec p_n → BitVec 2\)/)
  assert.doesNotMatch(lean(fixed), /p_n|p_d|hwhen|\(f_f :/)
  assert.match(lean(fixed), /r_address : BitVec 3/)
  const large = parseQSpec(family.replace('n preview 3', 'n preview 40'))
  assert.ok(large.previewIssue)
  assert.equal(exportLean(large.proofCircuit!), lean(family))
})

const definition = 'predicate period(g, step) = forall x in domain(g): g(x - step) == g(x)'
const legacy = family.replace(definition, '').replace('prove mismatch == 0', 'prove zero(mismatch)')
const custom = family.replace(definition,
  'predicate same(g, x, y) = g(x) == g(y)\n  predicate shifted(g, k) = forall t in domain(g): same(g, t - k, t)')
  .replace('when period(f, d)', 'when shifted(f, d)')
const weaker = family.replace(definition, 'predicate period(g, step) = g(0) == g(0)')

test('predicate definitions drive both the preview and the exported assumption', () => {
  const preview = (s: string) => parseQSpec(s.replace('d preview 4', 'd preview 2')).checks.join(' ')
  assert.match(preview(custom), /shifted\(f, d\) is false/)
  assert.equal(lean(custom), lean(family))
  assert.equal(lean(legacy), lean(family))
  assert.match(preview(weaker), /period\(f, d\) is true/)
  assert.notEqual(lean(weaker), lean(family))
  const inline = family.replace('when period(f, d)', 'when forall x in domain(f): f(x) < 4')
  assert.match(preview(inline), /is true/)
  assert.match(preview(inline.replace('f(x) < 4', 'f(x) < 3')), /is false/)
  for (const expr of ['typo(f, d)', 'period(f)', 'period(1, d)', 'mismatch == 0']) {
    assert.throws(() => parseQSpec(family.replace('when period(f, d)', 'when ' + expr)), QSpecError)
  }
  assert.throws(() => parseQSpec(family.replace(definition, 'predicate period(g, k) = period(g, k)')), /Recursive predicate/)
})

test('unsupported gates, duplicate identifiers, accidental fixed tables and malformed claims get diagnostics', () => {
  for (const s of [family.replace('apply H', 'apply T'), family.replace('nat d', 'nat n'),
    family.replace(previewSpec, '= [0, 1]'), family.replace('prove mismatch == 0', 'prove probe == 0'),
    family.replace('Qubit probe', 'QReg[n] probe'), family.replace('size n preview 3', 'size n preview 0')]) {
    assert.throws(() => parseQSpec(s), QSpecError)
  }
})

test('user functions and Candidates problem instances supply the same oracle without specializing Lean', () => {
  const problem = parseProblem(readFileSync(new URL('../examples/dihedral/d4.qproblem', import.meta.url), 'utf8'))
  const base = family.replace('nat d preview 4', 'nat d preview 4\n  nat s preview 1')
  const fromProblem = base.replace(previewSpec, 'preview problem(Dihedral4Reflection, s)')
  const inline = base.replace(previewSpec, 'preview (g) { let x = g mod 4 if g < 4 { return x } return (x - s + 4) mod 4 }')
  const table = representativeOracle(problem, 1)
  const program = parseQSpec(fromProblem, undefined, problem)
  const queryTable = (p: typeof program) => p.operations.find(op => op.query)?.query?.values
  assert.equal(queryTable(program), table)
  assert.deepEqual(queryTable(parseQSpec(inline)), table)
  assert.ok(Math.abs(probability(inline) - 0.5) < 1e-12)
  assert.equal(exportLean(program.proofCircuit!), lean(inline))
  assert.equal(lean(inline), lean(base.replace(previewSpec, '')))
  assert.match(parseQSpec(fromProblem).previewIssue!, /select Dihedral4Reflection/)
  assert.match(parseQSpec(fromProblem.replace('s preview 1', 's preview 9'), undefined, problem).previewIssue!, /Unknown s = 9/)
  assert.match(parseQSpec(fromProblem.replace('n preview 3', 'n preview 2'), undefined, problem).previewIssue!, /4 preview entries/)
  assert.equal(queryTable(parseQSpec(base.replace(previewSpec, ''), new Map([['f', table]]))), table)
  assert.deepEqual(queryTable(parseQSpec(family.replace(previewSpec, 'preview residue(4)'))), queryTable(parseQSpec(family)))
  assert.throws(() => parseQSpec(base.replace(previewSpec, 'preview (x) = typo')), /Unknown variable typo/)
  assert.match(parseQSpec(base.replace(previewSpec, 'preview (x) = x + 10')).previewIssue!, /output must be in/)
})

// Set LEAN to a Lean 4 executable to include actual kernel checks in this suite.
test('Lean accepts the universal and closed theorems and rejects a broken interference step', { skip: !process.env.LEAN }, () => {
  const check = (s: string) => spawnSync(process.env.LEAN!, ['--stdin'], { input: lean(s), encoding: 'utf8' })
  const simple = 'circuit Twice { Qubit q = zero apply X to q apply X to q measure q -> bit prove zero(bit) }'
  const expectsOne = 'circuit Flip { predicate set(v) = v == 1 Qubit q = zero apply X to q measure q -> b prove set(b) }'
  for (const source of [family, fixed, simple, custom, expectsOne, expectsOne.replace('prove set(b)', 'prove b < 2')]) {
    const result = check(source)
    assert.equal(result.status, 0, result.stdout + result.stderr)
  }
  const broken = family.replace('apply H to probe', 'apply X to probe')
  assert.ok(Math.abs(probability(broken) - 0.5) < 1e-12)
  const result = check(broken)
  assert.equal(result.status, 1, result.stdout + result.stderr)
  assert.match(result.stdout, /unsolved goals/)
  assert.equal(check(weaker).status, 1, 'Weakening the user-defined assumption should invalidate the general proof.')
})
