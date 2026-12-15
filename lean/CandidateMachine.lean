import Std

namespace CandidateMachine

-- Each path carries an integer amplitude with a common squared denominator.
-- Register 0 is the first declared register. Bit 0 is the least significant.
abbrev Basis := List Nat
abbrev Paths := List (Basis × Int)

inductive Gate where
  | x (register bit : Nat)
  | h (register bit : Nat)
  | query (address target : Nat)

def advance (f : Nat → Nat) (paths : Paths) (gate : Gate) : Paths :=
  paths.flatMap fun (basis, amplitude) =>
    match gate with
    | .query a t => [(basis.set t (basis[t]! ^^^ f basis[a]!), amplitude)]
    | .x r b => [(basis.set r (basis[r]! ^^^ 2^b), amplitude)]
    | .h r b =>
      let v := basis[r]!
      let flip := basis.set r (v ^^^ 2^b)
      if v.testBit b then [(flip, amplitude), (basis, -amplitude)]
      else [(basis, amplitude), (flip, amplitude)]

structure Outcome where
  value : Nat
  calls : Nat
  weight : Nat
  denom : Nat
  deriving Repr, DecidableEq

abbrev Run := List Outcome

def distinctBases : List Basis → List Basis
  | [] => []
  | x :: xs => if x ∈ xs then distinctBases xs else x :: distinctBases xs

def measure (paths : Paths) (readout calls denom : Nat) : Run :=
  (distinctBases (paths.map Prod.fst)).map fun basis =>
    let amplitude := ((paths.filter fun p => p.1 == basis).map Prod.snd).sum
    ⟨basis[readout]!, calls, amplitude.natAbs^2, denom⟩

def block (f : Nat → Nat) (initial : Basis) (gates : List Gate) (readout : Nat) : Run :=
  let paths := gates.foldl (advance f) [(initial, 1)]
  let calls := gates.countP fun | .query .. => true | _ => false
  let hs := gates.countP fun | .h .. => true | _ => false
  measure paths readout calls (2^hs)

def pureAnswer (value : Nat) : Run := [⟨value, 0, 1, 1⟩]

-- Each fresh sample uses the same oracle. Adaptive branches accumulate their own cost.
def bind (first : Run) (next : Nat → Run) : Run :=
  first.flatMap fun a => (next a.value).map fun b =>
    ⟨b.value, a.calls + b.calls, a.weight * b.weight, a.denom * b.denom⟩

def mass (outcomes : Run) (keep : Nat → Bool) : Nat × Nat :=
  let den := outcomes.foldl (fun d o => Nat.lcm d o.denom) 1
  let weights := outcomes.map fun o => if keep o.value then o.weight * (den / o.denom) else 0
  (weights.sum, den)

def meets (outcomes : Run) (accept : Nat → Bool) (required : Nat × Nat) (budget : Option Nat) : Prop :=
  let total := mass outcomes (fun _ => true)
  let good := mass outcomes accept
  total.1 = total.2 ∧ 0 < good.2 ∧ good.1 * required.2 ≥ required.1 * good.2 ∧
    ∀ o ∈ outcomes, 0 < o.weight → budget.elim True (fun b => o.calls ≤ b)

structure Metered where
  outcome : Outcome
  time : Nat
  space : Nat
  deriving Repr, DecidableEq

def finish (answer time space : Nat) : List Metered := [⟨⟨answer, 0, 1, 1⟩, time, space⟩]

def spend (time space : Nat) (rest : List Metered) : List Metered :=
  rest.map fun b => { b with time := time + b.time, space := max space b.space }

def sampled (law : Run) (time space : Nat) (next : Nat → List Metered) : List Metered :=
  law.flatMap fun a => (next a.value).map fun b =>
    ⟨⟨b.outcome.value, a.calls + b.outcome.calls, a.weight * b.outcome.weight, a.denom * b.outcome.denom⟩,
      time + b.time, max space b.space⟩

/-- Independent fresh samples. The continuation receives the rows in draw order. -/
def draws {α : Type} (sample : (Nat → α) → α) : Nat → (List Nat → α) → α
  | 0, next => next []
  | k+1, next => sample fun x => draws sample k (fun xs => next (x :: xs))

def binaryDot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, x, y => (x.testBit 0 && y.testBit 0) ^^ binaryDot n (x / 2) (y / 2)

/-- The result and sequential bit-scan charge of binary Gaussian elimination.
    Each visited column scans the rows and reserves a scan for back substitution. -/
def eliminate : Nat → List Nat → Nat × Nat
  | 0, _ => (0, 1)
  | n+1, rows =>
    let sweep := 8 * (rows.length + 1) * (n + 2)
    match rows.find? (fun r => r.testBit 0) with
    | none => (1, sweep)
    | some pivot =>
      let tail := pivot / 2
      let reduced := rows.map fun r => r / 2 ^^^ (if r.testBit 0 then tail else 0)
      let result := eliminate n reduced
      (2 * result.1 + (binaryDot n tail result.1).toNat, sweep + result.2)

def kernelVector (n : Nat) (rows : List Nat) := (eliminate n rows).1

theorem elimination_time (n : Nat) (rows : List Nat) :
    (eliminate n rows).2 ≤ 1 + 8 * (rows.length + 1) * (n+1) * n := by
  induction n generalizing rows with
  | zero => simp [eliminate]
  | succ n ih =>
    unfold eliminate
    split
    · simp only [Nat.mul_succ]; omega
    · rename_i pivot _
      let reduced := rows.map (fun r => r/2 ^^^ (if r.testBit 0 then pivot/2 else 0))
      have recTime := ih reduced
      have len : reduced.length = rows.length := by simp [reduced]
      rw [len] at recTime
      have grow := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (8*(rows.length+1)) (Nat.le_succ (n+1)))
      change 8*(rows.length+1)*(n+2) + (eliminate n reduced).2 ≤ _
      rw [Nat.mul_succ _ n]
      exact Nat.le_trans (Nat.add_le_add_left recTime _) (by
        change 8*(rows.length+1)*(n+2) + (1 + 8*(rows.length+1)*(n+1)*n) ≤
          1 + (8*(rows.length+1)*(n+2)*n + 8*(rows.length+1)*(n+2))
        change 8*(rows.length+1)*(n+1)*n ≤ 8*(rows.length+1)*(n+2)*n at grow
        omega)

/-- A resource property of all positive-weight paths of a metered execution. -/
def AllCosts (run : List Metered) (P : Nat → Nat → Prop) : Prop :=
  ∀ o ∈ run, 0 < o.outcome.weight → P o.time o.space

theorem costs_finish {answer time space : Nat} {P : Nat → Nat → Prop}
    (h : P time space) : AllCosts (finish answer time space) P := by
  intro o member _
  simp only [finish, List.mem_singleton] at member
  subst o
  exact h

theorem costs_spend {rest : List Metered} {time space : Nat} {P : Nat → Nat → Prop}
    (h : AllCosts rest (fun t s => P (time + t) (max space s))) :
    AllCosts (spend time space rest) P := by
  intro o member positive
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp member
  exact h b hb positive

theorem costs_sampled {law : Run} {time space : Nat} {next : Nat → List Metered}
    {P : Nat → Nat → Prop}
    (h : ∀ value, AllCosts (next value) (fun t s => P (time + t) (max space s))) :
    AllCosts (sampled law time space next) P := by
  intro o member positive
  obtain ⟨a, _, hb⟩ := List.mem_flatMap.mp member
  obtain ⟨b, hnext, rfl⟩ := List.mem_map.mp hb
  exact h a.value b hnext (Nat.pos_of_mul_pos_left positive)

theorem costs_draws {law : Run} {P : Nat → Nat → Prop} (k : Nat)
    (next : List Nat → List Metered) (h : ∀ xs, xs.length = k → AllCosts (next xs) P) :
    AllCosts (draws (sampled law 0 0) k next) P := by
  induction k generalizing next with
  | zero => exact h [] rfl
  | succ k ih =>
    apply costs_sampled
    intro x
    simpa using ih (fun xs => next (x :: xs)) (by
      intro xs len
      exact h (x :: xs) (by simp [len]))


@[simp] theorem binaryDot_zero (n x : Nat) : binaryDot n x 0 = false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [binaryDot, ih]

theorem binaryDot_xor (n x y z : Nat) :
    binaryDot n (x ^^^ y) z = (binaryDot n x z ^^ binaryDot n y z) := by
  induction n generalizing x y z with
  | zero => rfl
  | succ n ih =>
    simp only [binaryDot, Nat.testBit_xor, Nat.xor_div_two, ih]
    generalize x.testBit 0 = a
    generalize y.testBit 0 = b
    generalize z.testBit 0 = c
    generalize binaryDot n (x / 2) (z / 2) = u
    generalize binaryDot n (y / 2) (z / 2) = v
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> decide

def orthogonalRows (n : Nat) (rows : List Nat) (v : Nat) : Prop :=
  ∀ r ∈ rows, binaryDot n r v = false

private def reducedRow (pivot r : Nat) := r / 2 ^^^ (if r.testBit 0 then pivot / 2 else 0)

private theorem eliminateColumn {n v pivot : Nat} {rows : List Nat}
    (hp : rows.find? (fun r => r.testBit 0) = some pivot) :
    orthogonalRows (n+1) rows v ↔
      v.testBit 0 = binaryDot n (pivot / 2) (v / 2) ∧
      orthogonalRows n (rows.map (reducedRow pivot)) (v / 2) := by
  have odd := List.find?_some hp
  have member := List.mem_of_find?_eq_some hp
  change pivot.testBit 0 = true at odd
  have rowEq (bitEq : v.testBit 0 = binaryDot n (pivot / 2) (v / 2)) (r : Nat) :
      binaryDot (n+1) r v = false ↔ binaryDot n (reducedRow pivot r) (v / 2) = false := by
    cases h : r.testBit 0 <;> simp [binaryDot, reducedRow, h, bitEq, binaryDot_xor, Bool.xor_comm]
  constructor
  · intro h
    have atPivot := h pivot member
    simp only [binaryDot, odd, Bool.true_and] at atPivot
    have bitEq : v.testBit 0 = binaryDot n (pivot / 2) (v / 2) := by
      cases h₁ : v.testBit 0 <;> cases h₂ : binaryDot n (pivot / 2) (v / 2) <;> simp_all
    refine ⟨bitEq, ?_⟩
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact (rowEq bitEq s).mp (h s hs)
  · rintro ⟨bitEq, h⟩ r hr
    exact (rowEq bitEq r).mpr (h _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

private theorem packBits (x : Nat) (b : Bool) :
    (2*x + b.toNat) / 2 = x ∧ (2*x + b.toNat).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero, Bool.toNat] <;> omega

/-- The decoder returns a null vector. It returns zero only for a trivial kernel. -/
theorem kernelVector_spec (n : Nat) (rows : List Nat) :
    let answer := kernelVector n rows
    answer < 2^n ∧ orthogonalRows n rows answer ∧
      (answer = 0 → ∀ v < 2^n, orthogonalRows n rows v → v = 0) := by
  induction n generalizing rows with
  | zero => exact ⟨by simp [kernelVector, eliminate], fun _ _ => rfl, by intros; omega⟩
  | succ n ih =>
    simp only [kernelVector, eliminate]
    cases hp : rows.find? (fun r => r.testBit 0) with
    | none =>
      simp only
      refine ⟨by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega, ?_, by simp⟩
      intro r hr
      have h := List.find?_eq_none.mp hp r hr
      simp [binaryDot, Bool.eq_false_iff.mpr h]
    | some p =>
      let rs := rows.map (reducedRow p)
      let hi := kernelVector n rs
      let bit := binaryDot n (p / 2) hi
      change 2*hi + bit.toNat < _ ∧ orthogonalRows _ rows _ ∧ _
      obtain ⟨hlt, hrows, hzero⟩ := ih rs
      change hi < _ at hlt
      have pack := packBits hi bit
      refine ⟨by have := Bool.toNat_le bit; rw [Nat.pow_succ]; omega, ?_, ?_⟩
      · change orthogonalRows (n+1) rows (2*hi + bit.toNat)
        apply (eliminateColumn hp).2
        rw [pack.1, pack.2]
        exact ⟨rfl, hrows⟩
      · intro hz v hv hs
        change 2*hi + bit.toNat = 0 at hz
        obtain ⟨hb, hr⟩ := (eliminateColumn hp).1 hs
        have hh : hi = 0 := by omega
        have hvh := hzero hh (v/2) (by rw [Nat.pow_succ] at hv; omega) hr
        simp [hvh, binaryDot_zero, Nat.testBit_zero] at hb
        omega

end CandidateMachine
