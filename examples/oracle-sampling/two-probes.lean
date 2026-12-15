-- This file is checked in the namespace of the generated problem–candidate pair.
theorem probe_law (n k : Nat) (f : BitVec n → BitVec n)
    (hn : 0 < n) (hf : promise n k f) :
    block_Probe n f = [⟨0, 1, 1, 2⟩, ⟨k, 1, 1, 2⟩] := by
  have hpow : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have atZero := hf (BitVec.ofNat n 0)
  have atOne := hf (BitVec.ofNat n 1)
  simp [key, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow] at atZero atOne
  simp [block_Probe, gates_Probe, block, advance, CandidateMachine.measure, atZero, atOne,
    distinctBases, List.filter]

theorem correct : Correct := by
  intro n k f hn _ _ hf
  have sample := probe_law n k f hn hf
  have widths : max 1 n = n := Nat.max_eq_right hn
  by_cases hz : k = 0
  · subst k
    simp [run, execution, sample, sampled, spend, finish, meets, mass, accepts,
      requiredSuccess, queryBudget, widths, hn]
  · simp [run, execution, sample, sampled, spend, finish, meets, mass, accepts,
      requiredSuccess, queryBudget, widths, hn, hz, Ne.symm hz] <;> decide

theorem resources_verified : ResourceBounds := by
  refine ⟨4, 1, by decide, ?_⟩
  intro n k f hn _ _ hf
  have widths : max 1 n = n := Nat.max_eq_right hn
  have sample := probe_law n k f hn hf
  by_cases hz : k = 0 <;>
    simp [AllCosts, execution, sample, gates_Probe, sampled, spend, finish, widths, hn,
      hz, timeBound, spaceBound] <;> omega

theorem verified : Solves := ⟨correct, resources_verified⟩
