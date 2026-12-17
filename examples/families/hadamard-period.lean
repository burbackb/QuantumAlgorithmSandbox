-- Each application composes the cost of one sample with its continuation.
theorem resources_verified : ResourceBounds := by
  refine ⟨40, 1, by decide, ?_⟩
  intro n r f hn _ _ _ hf
  have widths : max 1 n = n := Nat.max_eq_right hn
  simp only [widths, hn, Nat.le_refl, true_and]
  unfold execution
  apply costs_sampled
  intro a
  apply costs_sampled
  intro b
  apply costs_finish
  simp [gates_HadamardSample, timeBound, spaceBound, widths] <;> omega
