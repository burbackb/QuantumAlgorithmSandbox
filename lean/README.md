# Proving a candidate against a problem

Open `examples/oracle-sampling/hidden-label.qproblem` and `two-probes.qcandidate` from the same directory in Candidates. **Check selected** simulates the preview. **Check in Lean** checks the current sources for all declared sizes, allowed hidden values and promised oracles. Click a candidate filename to choose a pair when multiple candidates are selected.

The local workbench uses the Lean executable on PATH or the path in the `LEAN` environment variable. The command-line equivalent for the example is

```sh
npm run proof -- examples/oracle-sampling/hidden-label.qproblem examples/oracle-sampling/two-probes.qcandidate examples/oracle-sampling/two-probes.lean
```

## Writing a proof

Use **Export problem (Lean)** beside the problem selector to start with just the problem. The standalone file defines the machine, the permitted oracle and hidden values, the acceptance rule, and `Solves execution` for a proposed execution. It includes the declared success probability, query budget and resource bounds. The candidate receives the public sizes and the oracle. The hidden value appears only in the specification. For an LLM working with the workbench, ask for a `.qcandidate`, then select that candidate to generate its goal and check its machine execution. A separately declared oracle claim is available under **Export oracle claim (Lean)**.

With **Automatic** selected, **Export goal** downloads the statement for the current candidate and problem with the automatic tactic attempt. With a named proof selected, **Export proof** includes that proof's lemmas and final theorem. Both produce the standalone source used by **Check in Lean** for the same selections.

Run `lean exported.lean` to check the downloaded file and print the target theorem’s axiom dependencies. From this repository, `npm run proof -- exported.lean` also applies the workbench’s axiom allowlist. The local server and the CLI start the executable named by `LEAN` (default `lean` on PATH), and send the generated source on standard input.

Local proofs under `examples/` appear in the proof selector at startup. To register other trusted proof files, set `WORKBENCH_LEAN_PROOFS` to their paths before starting the workbench, separated by the platform path delimiter. The CLI accepts a proof path directly. The browser submits problem and candidate sources and a registered proof identifier.

## Supported programs

In Candidates, choose a quantum block and a hidden value, then select **Open in Circuit**. **Instance copy** shows an editable, standalone QSpec file with a concrete oracle table, widths and gates. Switching views retains your instance edits for that block, problem and hidden value during the session. **Candidate source** shows the original declaration and updates the in-memory candidate as you type. Its diagram uses the selected preview oracle. Use **Export candidate** to save the complete candidate, including the classical wrapper.

For example, `circuit FourierRow(f) { … }` in the Simon candidate and the legacy spelling `quantum FourierRow(f) { … }` use the Circuit editor's QSpec parser. At input width two, `apply each H to address` expands to `apply H to address[0]` and `apply H to address[1]` in the instance copy.

The Lean machine supports basis-state preparation, H, X, coherent XOR oracle queries and a final unsigned register readout. Register widths may be fixed or taken from the selected oracle with `inputWidth(f)` and `outputWidth(f)`. Use `zero` for an all-zero register, `apply each H to r` for a tensor power, and `r[last]` for the least significant qubit. `readout r as UInt` takes its width from the register. The shared parser preserves symbolic widths for Lean. Numerical simulation also supports QSpec gate definitions and expressions.

Candidates may sample fresh blocks, assign natural-valued expressions, branch and return. The exporter reports unsupported operations such as arbitrary complex gates or classical helper definitions. The machine combines amplitudes for identical basis states before squaring. It tracks calls, time and space along each measurement branch.

## Proving asymptotic complexity

Declare the target in the problem so every candidate faces the same bound. For example, the cyclic period problem specifies an oracle on `n`-bit addresses and requires

```text
success >= 2/3
calls to f <= 2
time <= O(n)
space <= O(n)
```

Query, time and space bounds are independently optional. An explicit bound such as `time <= 9*n + 11` must hold at every admissible size. For `time <= O(g(n))`, a proof supplies a positive constant and a cutoff. At every admissible width beyond the cutoff, every positive-weight execution for every promised oracle must take at most the constant times `g(n)` steps. With multiple size parameters the cutoff applies to their sum and the bound may depend on each parameter. Big-O requires a declared size. An exact bound can also verify a fixed-size problem.

Select **Time and space only** in the Lean panel to check a proof of `resources_verified : ResourceBounds`. The two-sample Hadamard candidate has a checked proof that time and space are each at most `40*n` for every `n ≥ 1`. Its all-width success probability remains an open goal. To reproduce the complexity proof, run

```sh
npm run proof -- --resources examples/families/shor-period.qproblem examples/families/hadamard-period.qcandidate examples/families/hadamard-period.lean
```

Select **Correctness and resources** to check `verified : Solves`, which combines the success probability, any query budget and the time and space requirements for the same candidate execution. The two-probe hidden-label example above includes a proof of this combined theorem. The preview reports the largest time and peak space observed for each instance. A finite preview can expose an explicit budget violation. A passing asymptotic claim requires a Lean proof.

To prove a bound from program structure, unfold `execution` and apply `costs_sampled` at each sample. This leaves a goal for its continuation at an arbitrary measured value. Use `costs_spend` for a classical step and `costs_finish` for a return. The rules add time and take the maximum of peak space across successive steps. The Hadamard proof uses these rules twice for sampling and once for the final classical expression. It does not need a formula for the measurement probabilities.

### Cost model

- **Time** counts sequential steps. A sample prepares each allocated qubit, charges one step per primitive gate or black-box query, copies each readout bit and takes one control step. Applying H to each of `n` qubits costs `n` gates. Oracle implementation costs are external to this model.
- **Space** counts the maximum simultaneously allocated classical bits plus qubits. Sampling keeps existing classical variables live while the quantum registers and classical readout buffer coexist. Returning from a sample releases the quantum registers. Reassigning a variable releases its old buffer after the new value is ready. Simulator state vectors and program text are outside this measure.
- **Classical operations** use allocated bit widths. Reading a variable or literal copies its buffer. Binary operations evaluate left to right and charge for scanning the operands and destination. Multiplication also charges one step per bit product. Supported expressions include comparisons, addition, multiplication, min, max, xor, bit length and powers of two. Each assignment, branch or return adds one control step. The exporter and simulator use the same width and temporary-storage rules in `src/resourceCost.ts`.

The Lean theorem covers the generated machine program. The source translator and its cost rules are part of the trusted model. The bounds describe a single execution of the candidate, including its classical processing. They exclude the cost of running the workbench or checking the proof.

## Simon's algorithm

Open `examples/simon/xor-mask.qproblem` and `examples/simon/fourier-recovery.qcandidate` in Candidates. Select **Correctness and resources** and check the matching `fourier-recovery.lean` proof. The equivalent command is

```sh
npm run proof -- examples/simon/xor-mask.qproblem examples/simon/fourier-recovery.qcandidate examples/simon/fourier-recovery.lean
```

At every positive width `n`, the oracle may use any labels that satisfy `f(x) = f(y) ↔ x = y ∨ x XOR y = s`. An injective oracle has mask zero. The candidate uses exactly `n + 2` queries and returns the entire mask with probability at least `3/4`, in `O(n³)` sequential steps and `O(n²)` peak bits plus qubits in the workbench model.

The candidate uses two general operations. `rows = samples Block(f) count inputWidth(f) + 2` takes independent fresh measurements of the same block and retains the resulting binary matrix. Counts can use constants, oracle widths, addition and multiplication. `v = kernelVector(rows)` performs elimination over GF(2) and returns a nonzero null vector when one exists, or zero for a full-rank matrix. The matrix readout width determines the number of columns, even when there are zero draws. Lean reasons about the rounds by induction. The numerical preview enumerates measurement histories and enforces the existing branch limit.

The proof derives the parity statistics of a single row from the two Hadamard layers and the oracle gate. The true mask passes every equation, and any other nonzero mask passes a fresh equation with probability one half. A union bound over the competing masks gives the recovery guarantee. The elimination proof counts the columns actually visited, with a width-dependent charge for each row scan and storage for the input, working matrices, pivots and scratch.
