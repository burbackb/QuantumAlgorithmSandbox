/-
Simon's bounded-error algorithm, for an arbitrary promised n-bit oracle.

queries_exact counts the query in every actual FourierRow execution.
correct_of_row_weights reduces recovery to parity statistics of a single row.
fourier_bias derives those statistics by pulling an observable backwards
through the emitted gates and applying the oracle promise between the layers.
correct and resources_verified establish the two parts of verified.
-/

private theorem one_query (n : Nat) (f : BitVec n → BitVec n)
    (o : Outcome) (h : o ∈ block_FourierRow n f) : o.calls = 1 := by
  unfold block_FourierRow block CandidateMachine.measure at h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  simp [gates_FourierRow, List.countP_map, Function.comp_def]

private theorem sample_calls (law : Run) (one : ∀ a ∈ law, a.calls = 1)
    (k : Nat) (next : List Nat → List Metered) (c : Nat)
    (hc : ∀ xs o, o ∈ next xs → o.outcome.calls = c) :
    ∀ o ∈ draws (sampled law 0 0) k next, o.outcome.calls = k+c := by
  induction k generalizing next with
  | zero => simpa [draws] using hc []
  | succ k ih =>
    intro o h
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    have hcall := ih (fun xs => next (a.value :: xs)) (fun xs => hc (a.value :: xs)) b hb
    change a.calls + b.outcome.calls = _
    rw [one _ ha, hcall]
    omega

theorem queries_exact (n : Nat) (f : BitVec n → BitVec n)
    (o : Outcome) (h : o ∈ run n f) : o.calls = n+2 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact sample_calls _ (one_query n f) (n+2) _ 0 (by
    intro xs v hv
    simp [spend, finish] at hv
    subst v
    rfl) b hb



-- Weighted expectations over independent rows. All calculations use integers.
private def total {α : Type} (xs : List α) (g : α → Nat) := (xs.map g).sum

private theorem total_cons {α : Type} (x : α) (xs : List α) (g : α → Nat) :
    total (x::xs) g = g x + total xs g := rfl

private theorem total_ext {α : Type} {xs : List α} {g h : α → Nat}
    (he : ∀ x ∈ xs, g x = h x) : total xs g = total xs h := by
  unfold total
  rw [List.map_congr_left he]

private theorem total_le {α : Type} (xs : List α) (g h : α → Nat)
    (le : ∀ x ∈ xs, g x ≤ h x) : total xs g ≤ total xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (le a (by simp)) (ih (fun x hx => le x (by simp [hx])))

private theorem total_add {α : Type} (xs : List α) (g h : α → Nat) :
    total xs (fun x => g x + h x) = total xs g + total xs h := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total_cons, ih]; omega

private theorem total_scale {α : Type} (xs : List α) (g : α → Nat) (b : Nat) :
    total xs (fun x => g x * b) = total xs g * b := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total_cons, ih, Nat.add_mul]

private theorem total_const {α : Type} (xs : List α) (b : Nat) :
    total xs (fun _ => b) = xs.length * b := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total_cons, ih, List.length_cons, Nat.add_mul]; omega

private def expectation (law : Run) (g : Nat → Nat) :=
  total law (fun a => a.weight * g a.value)

private def independent (law : Run) : Nat → (List Nat → Nat) → Nat
  | 0, g => g []
  | k+1, g => expectation law (fun y => independent law k (fun ys => g (y::ys)))

private theorem independent_le {law : Run} (k : Nat) (g h : List Nat → Nat)
    (le : ∀ ys, g ys ≤ h ys) : independent law k g ≤ independent law k h := by
  induction k generalizing g h with
  | zero => exact le []
  | succ k ih => exact total_le law _ _ (fun a _ => Nat.mul_le_mul_left _ (ih _ _ (fun ys => le (a.value::ys))))

private theorem independent_add {law : Run} (k : Nat) (g h : List Nat → Nat) :
    independent law k (fun ys => g ys + h ys) = independent law k g + independent law k h := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih =>
    simp only [independent, expectation]
    rw [← total_add]
    apply total_ext
    intro a _
    rw [ih, Nat.mul_add]

private theorem independent_const (law : Run) (k c : Nat) :
    independent law k (fun _ => c) = (expectation law (fun _ => 1))^k * c := by
  induction k with
  | zero => simp [independent]
  | succ k ih =>
    simp only [independent, ih, expectation, Nat.mul_one, total_scale, Nat.pow_succ]
    ac_rfl

private theorem independent_sum {law : Run} (k : Nat) (vs : List Nat) (g : Nat → List Nat → Nat) :
    independent law k (fun ys => total vs (fun v => g v ys)) =
      total vs (fun v => independent law k (g v)) := by
  induction vs with
  | nil => simp [total, independent_const]
  | cons v vs ih =>
    simp only [total_cons, independent_add, ih]

private theorem all_pass (law : Run) (k : Nat) (p : Nat → Bool) :
    independent law k (fun ys => (ys.all p).toNat) = (expectation law (fun y => (p y).toNat))^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold independent expectation
    rw [Nat.pow_succ, Nat.mul_comm, ← total_scale]
    apply total_ext
    intro a _
    cases h : p a.value <;> simp [h, independent_const, ih, expectation, Nat.mul_assoc]


private def passes (n v : Nat) (ys : List Nat) := ys.all (fun y => !(binaryDot n y v))

private theorem passes_iff (n v : Nat) (ys : List Nat) :
    passes n v ys = true ↔ orthogonalRows n ys v := by
  simp [passes, orthogonalRows, List.all_eq_true]

private theorem term_le_total {α : Type} (xs : List α) (g : α → Nat)
    (v : α) (hv : v ∈ xs) : g v ≤ total xs g := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hv with rfl | h
    · omega
    · have := ih h; omega

private def impostor (n s v : Nat) (ys : List Nat) :=
  if v = 0 ∨ v = s then 0 else (passes n v ys).toNat

private theorem failure_cover (n s : Nat) (hs : s < 2^n) (ys : List Nat) :
    (passes n s ys).toNat ≤ (decide (kernelVector n ys = s)).toNat +
      total (List.range (2^n)) (fun v => impostor n s v ys) := by
  generalize ha : kernelVector n ys = a
  obtain ⟨lt, valid, complete⟩ := kernelVector_spec n ys
  rw [ha] at lt valid complete
  cases h : passes n s ys with
  | false => simp
  | true =>
    by_cases eq : a = s
    · simp [eq]
    · have nz : a ≠ 0 := by
        intro z
        exact eq (z.trans (complete z s hs ((passes_iff ..).mp h)).symm)
      have one := term_le_total (List.range (2^n)) (fun v => impostor n s v ys) a (List.mem_range.mpr lt)
      simpa [impostor, eq, nz, (passes_iff ..).mpr valid] using one

/-- Reduction of recovery to single-row measurements. H is half of the common
    row denominator. The hypotheses are on the actual supplied run. -/
private theorem recovery_weight (n s H : Nat) (hs : s < 2^n) (law : Run)
    (keep : expectation law (fun y => (!(binaryDot n y s)).toNat) = 2*H)
    (balanced : ∀ v < 2^n, v ≠ 0 → v ≠ s →
      expectation law (fun y => (!(binaryDot n y v)).toNat) ≤ H) :
    3 * (2*H)^(n+2) ≤ 4 * independent law (n+2) (fun ys => (decide (kernelVector n ys = s)).toNat) := by
  have cover := @independent_le law (n+2) _ _ (failure_cover n s hs)
  simp only [passes, all_pass, keep, independent_add, independent_sum] at cover
  have contribution (v : Nat) (hv : v ∈ List.range (2^n)) :
      independent law (n+2) (impostor n s v) ≤ H^(n+2) := by
    unfold impostor
    by_cases skip : v = 0 ∨ v = s
    · simp [impostor, skip, independent_const]
    · simp only [impostor, skip, if_false, passes, all_pass]
      exact Nat.pow_le_pow_left (balanced v (List.mem_range.mp hv) (fun h => skip (Or.inl h)) (fun h => skip (Or.inr h))) _
  have upper := total_le (List.range (2^n)) _ _ contribution
  simp only [total_const, List.length_range] at upper
  have factor : 4 * (2^n * H^(n+2)) = (2*H)^(n+2) := by
    rw [Nat.mul_pow, Nat.pow_add 2 n 2]
    simp only [Nat.reducePow]
    ac_rfl
  omega


private theorem total_append {α : Type} (xs ys : List α) (g : α → Nat) :
    total (xs ++ ys) g = total xs g + total ys g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [List.cons_append, total_cons, ih, Nat.add_assoc]

private theorem total_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, total_cons, total_append, ih]

private theorem total_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by simp [total, Function.comp_def]

private def meteredWeight (xs : List Metered) (g : Nat → Nat) :=
  total xs (fun o => o.outcome.weight * g o.outcome.value)

private theorem weighted_draws (law : Run) (k : Nat) (next : List Nat → List Metered)
    (g : Nat → Nat) :
    meteredWeight (draws (sampled law 0 0) k next) g =
      independent law k (fun ys => meteredWeight (next ys) g) := by
  induction k generalizing next with
  | zero => rfl
  | succ k ih =>
    simp only [draws, independent, meteredWeight, sampled, expectation, total_flatMap, total_map]
    apply total_ext
    intro a _
    simp only [Nat.mul_assoc]
    have recursiveWeight := ih (fun ys => next (a.value :: ys))
    unfold meteredWeight at recursiveWeight
    rw [← recursiveWeight]
    simp only [Nat.mul_comm a.weight, total_scale]

private theorem run_weight (n : Nat) (f : BitVec n → BitVec n) (g : Nat → Nat) :
    expectation (run n f) g =
      independent (block_FourierRow n f) (n+2) (fun ys => g (kernelVector n ys)) := by
  unfold run expectation execution
  simp only [spend, total_map]
  rw [show ∀ xs, total xs (fun x : Metered => x.outcome.weight * g x.outcome.value) =
      meteredWeight xs g from fun _ => rfl, weighted_draws]
  simp [meteredWeight, spend, finish, total, kernelVector]

private theorem draws_den (law : Run) (d : Nat) (hd : ∀ a ∈ law, a.denom = d)
    (k : Nat) (next : List Nat → List Metered)
    (hc : ∀ xs o, o ∈ next xs → o.outcome.denom = 1) :
    ∀ o ∈ draws (sampled law 0 0) k next, o.outcome.denom = d^k := by
  induction k generalizing next with
  | zero => simpa [draws] using hc []
  | succ k ih =>
    intro o ho
    obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp ho
    obtain ⟨b, hnext, rfl⟩ := List.mem_map.mp hb
    change a.denom * b.outcome.denom = _
    rw [hd _ ha, ih _ (fun xs => hc (a.value::xs)) _ hnext, Nat.pow_succ, Nat.mul_comm]

private theorem row_den (n : Nat) (f : BitVec n → BitVec n) :
    ∀ a ∈ block_FourierRow n f, a.denom = 2^(n+n) := by
  intro a h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  simp [gates_FourierRow, List.countP_map, Function.comp_def]

private theorem run_den (n : Nat) (f : BitVec n → BitVec n) :
    ∀ o ∈ run n f, o.denom = (2^(n+n))^(n+2) := by
  intro o h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact draws_den _ _ (row_den n f) (n+2) _ (by
    intro xs v hv
    simp [spend, finish] at hv
    subst v
    rfl) b hb

private theorem fold_den (xs : Run) (d : Nat) (h : ∀ a ∈ xs, a.denom = d) :
    xs.foldl (fun x a => Nat.lcm x a.denom) d = d := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, h a (by simp), Nat.lcm_self]
    exact ih (fun a ha => h a (by simp [ha]))

private theorem common_mass (xs : Run) (d : Nat) (hd : 0 < d) (ne : xs ≠ [])
    (h : ∀ a ∈ xs, a.denom = d) (p : Nat → Bool) :
    mass xs p = (expectation xs (fun x => (p x).toNat), d) := by
  have den : xs.foldl (fun x a => Nat.lcm x a.denom) 1 = d := by
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp only [List.foldl_cons, Nat.lcm_one_left, h a (by simp)]
      exact fold_den xs d (fun a ha => h a (by simp [ha]))
  unfold mass
  simp only [den, Prod.mk.injEq, and_true]
  apply total_ext
  intro a ha
  cases q : p a.value <;> simp [h a ha, q, Nat.div_self hd]

/-- A row certificate suffices for the ordinary machine's full success and
    query contract, including the injective case. -/
theorem correct_of_row_weights
    (law : ∀ (n s : Nat) (f : BitVec n → BitVec n), 0 < n → s < 2^n → promise n s f →
      ∃ H, 2*H = 2^(n+n) ∧
        expectation (block_FourierRow n f) (fun _ => 1) = 2*H ∧
        expectation (block_FourierRow n f) (fun y => (!(binaryDot n y s)).toNat) = 2*H ∧
        ∀ v < 2^n, v ≠ 0 → v ≠ s →
          expectation (block_FourierRow n f) (fun y => (!(binaryDot n y v)).toNat) ≤ H) :
    Correct := by
  intro n s f hn _ hs hp
  have widths : max 1 n = n := Nat.max_eq_right hn
  simp only [widths, hn, Nat.le_refl, true_and]
  obtain ⟨H, scale, norm, keep, balance⟩ := law n s f hn hs hp
  have recovery := recovery_weight n s H hs _ keep balance
  have positive : 0 < (2^(n+n))^(n+2) := Nat.pow_pos (Nat.two_pow_pos _)
  have totalWeight : expectation (run n f) (fun _ => 1) = (2^(n+n))^(n+2) := by
    rw [run_weight, independent_const, norm, scale, Nat.mul_one]
  have nonempty : run n f ≠ [] := by
    intro empty
    rw [empty] at totalWeight
    change 0 = _ at totalWeight
    omega
  have massEq := common_mass _ _ positive nonempty (run_den n f)
  unfold meets
  rw [massEq, massEq]
  change expectation (run n f) (fun _ => 1) = _ ∧ _ ∧ _ ∧ _
  refine ⟨totalWeight, positive, ?_, ?_⟩
  · change _ * 4 ≥ 3 * ((2^(n+n))^(n+2))
    rw [run_weight, ← scale]
    simpa [accepts, Nat.mul_comm] using recovery
  · intro o ho _
    exact Nat.le_of_eq (queries_exact n f o ho)


-- Pull an observable backwards through an unnormalised Hadamard. Its one-bit
-- entries are indexed by the two computational histories in the Born square.
private abbrev Kernel := Nat → Nat → Int
private abbrev Local := Bool → Bool → Int
private def sign (b : Bool) : Int := if b then -1 else 1
private def had (a b : Bool) := sign (a && b)
private def low (x : Nat) := x.testBit 0
private def forceBit (i x : Nat) (b : Bool) :=
  if x.testBit i = b then x else x ^^^ 2^i
private def both (g : Bool → Int) := g false + g true
private def pull (i : Nat) (K : Kernel) : Kernel := fun x y =>
  both fun b => both fun c =>
    had (x.testBit i) b * had (y.testBit i) c * K (forceBit i x b) (forceBit i y c)
private def tensor (A : Local) (K : Kernel) : Kernel := fun x y =>
  A (low x) (low y) * K (x/2) (y/2)
private def localPull (A : Local) : Local := fun a d =>
  both fun b => both fun c => had a b * had d c * A b c

private theorem force_zero (x : Nat) (b : Bool) :
    low (forceBit 0 x b) = b ∧ (forceBit 0 x b)/2 = x/2 := by
  unfold low forceBit
  split <;> rename_i h
  · exact ⟨h,rfl⟩
  · rw [Nat.testBit_xor, Nat.xor_div_two]
    simp only [Nat.testBit_two_pow, decide_true, Nat.reducePow, Nat.reduceDiv, Nat.xor_zero]
    cases hx : x.testBit 0 <;> cases b <;> simp_all

private theorem force_succ (i x : Nat) (b : Bool) :
    low (forceBit (i+1) x b) = low x ∧
    (forceBit (i+1) x b)/2 = forceBit i (x/2) b := by
  simp only [low, forceBit, Nat.testBit_succ]
  split
  · exact ⟨rfl,rfl⟩
  · simp [Nat.testBit_xor, Nat.testBit_two_pow, Nat.xor_div_two, Nat.pow_succ]

private theorem pull_zero (A : Local) (K : Kernel) :
    pull 0 (tensor A K) = tensor (localPull A) K := by
  funext x y
  simp only [pull, tensor, both, localPull, (force_zero ..).1, (force_zero ..).2,
    Int.add_mul, Int.mul_assoc]
  rfl

private theorem pull_succ (i : Nat) (A : Local) (K : Kernel) :
    pull (i+1) (tensor A K) = tensor A (pull i K) := by
  funext x y
  simp only [pull, tensor, both, (force_succ ..).1, (force_succ ..).2, Nat.testBit_succ,
    Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private def scaled (c : Int) (K : Kernel) : Kernel := fun x y => c * K x y

private def delta : Kernel := fun x y => if x = y then 1 else 0
private def component (shift active : Bool) : Local := fun a b =>
  if shift && active then (if a != b then 1 else 0)
  else if a = b then sign (active && a) else 0

private theorem local_swap (shift active a b : Bool) :
    localPull (component shift active) a b = 2 * component (!shift) active a b := by
  cases shift <;> cases active <;> cases a <;> cases b <;> decide

private def observable (shift : Bool) : Nat → Nat → Kernel
  | 0, _ => delta
  | n+1, v => tensor (component shift (low v)) (observable shift n (v/2))

private theorem pull_indices (bits : List Nat) (A : Local) (K : Kernel) :
    (bits.map Nat.succ).foldr pull (tensor A K) = tensor A (bits.foldr pull K) := by
  induction bits with
  | nil => rfl
  | cons i bits ih => simpa only [List.map_cons, List.foldr_cons, ih] using pull_succ i A (bits.foldr pull K)

private theorem pull_layer (mode : Bool) (n v : Nat) :
    (List.range n).foldr pull (observable mode n v) =
      scaled (2^(n : Nat)) (observable (!mode) n v) := by
  induction n generalizing v with
  | zero => funext x y; simp [observable, scaled]
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.foldr_cons, observable, pull_indices, pull_zero, ih]
    funext x y
    simp only [tensor, local_swap, scaled, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]


private def isum {α : Type} (xs : List α) (g : α → Int) := (xs.map g).sum
private theorem isum_cons {α : Type} (a : α) (xs : List α) (g : α → Int) :
    isum (a::xs) g = g a + isum xs g := rfl
private theorem isum_ext {α : Type} {xs : List α} {g h : α → Int}
    (he : ∀ x ∈ xs, g x = h x) : isum xs g = isum xs h := by
  unfold isum
  rw [List.map_congr_left he]
private theorem isum_append {α : Type} (xs ys : List α) (g : α → Int) :
    isum (xs ++ ys) g = isum xs g + isum ys g := by
  induction xs with
  | nil => simp [isum]
  | cons a xs ih => simp [isum_cons, ih, Int.add_assoc]
private theorem isum_flat {α β : Type} (xs : List α) (f : α → List β) (g : β → Int) :
    isum (xs.flatMap f) g = isum xs (fun x => isum (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, isum_append, isum_cons, ih]
private theorem isum_map {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
    isum (xs.map f) g = isum xs (fun x => g (f x)) := by simp [isum, Function.comp_def]
private theorem isum_add {α : Type} (xs : List α) (g h : α → Int) :
    isum xs (fun x => g x + h x) = isum xs g + isum xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isum_cons, ih]; omega
private theorem isum_mul {α : Type} (xs : List α) (g : α → Int) (b : Int) :
    isum xs (fun x => b * g x) = b * isum xs g := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum_cons, ih, Int.mul_add]
private theorem isum_zero {α : Type} (xs : List α) : isum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isum_cons, ih]
private theorem isum_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Int) :
    isum xs (fun x => isum ys (g x)) = isum ys (fun y => isum xs (fun x => g x y)) := by
  induction xs with
  | nil => change 0 = isum ys (fun _ => 0); simp [isum_zero]
  | cons x xs ih => simp only [isum_cons, isum_add, ih]

private structure Ray where
  x : Nat
  tag : Nat
  amp : Int

private def encode (r : Ray) : Basis × Int := ([r.x, r.tag], r.amp)
private def branch (i : Nat) (r : Ray) (b : Bool) : Ray :=
  ⟨forceBit i r.x b, r.tag, r.amp * had (r.x.testBit i) b⟩
private def hstep (p : List Ray) (i : Nat) :=
  p.flatMap fun r => [branch i r false, branch i r true]

private theorem encode_h (f : Nat → Nat) (p : List Ray) (i : Nat) :
    advance f (p.map encode) (.h 0 i) = (hstep p i).map encode := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, advance, List.flatMap_cons] at ih ⊢
    simp only [hstep, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    cases h : r.x.testBit i <;>
      simp [encode, branch, forceBit, had, sign, h, ih, hstep] <;>
      simpa [encode, branch, forceBit, had, sign, hstep] using ih

private def layer (n : Nat) (p : List Ray) := (List.range n).foldl hstep p
private theorem encode_layer (f : Nat → Nat) (p : List Ray) (bits : List Nat) :
    (bits.map (Gate.h 0)).foldl (advance f) (p.map encode) =
      (bits.foldl hstep p).map encode := by
  induction bits generalizing p with
  | nil => rfl
  | cons i bits ih => simp [encode_h, ih]

private def rayQuery (f : Nat → Nat) (r : Ray) : Ray := {r with tag := r.tag ^^^ f r.x}
private theorem encode_query (f : Nat → Nat) (p : List Ray) :
    advance f (p.map encode) (.query 0 1) = (p.map (rayQuery f)).map encode := by
  induction p with
  | nil => rfl
  | cons a xs ih => simp [advance, encode, rayQuery] at *; exact ih

private def pairTerm (K : Kernel) (a b : Ray) :=
  if a.tag = b.tag then a.amp * b.amp * K a.x b.x else 0
private def moment (p : List Ray) (K : Kernel) :=
  isum p fun a => isum p fun b => pairTerm K a b

private theorem moment_step (p : List Ray) (K : Kernel) (i : Nat) :
    moment (hstep p i) K = moment p (pull i K) := by
  simp only [moment, hstep, isum_flat, isum_cons, show ∀ (g : Ray → Int), isum [] g = 0 from fun _ => rfl,
    Int.add_zero, ← isum_add]
  apply isum_ext
  intro a _
  apply isum_ext
  intro b _
  by_cases h : a.tag = b.tag <;> simp [pairTerm, branch, pull, both, h, Int.mul_add, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

private theorem moment_fold (p : List Ray) (bits : List Nat) (K : Kernel) :
    moment (bits.foldl hstep p) K = moment p (bits.foldr pull K) := by
  induction bits generalizing p with
  | nil => rfl
  | cons i bits ih => simp only [List.foldl_cons, List.foldr_cons, ih, moment_step]

private theorem moment_scale (p : List Ray) (K : Kernel) (c : Int) :
    moment p (scaled c K) = c * moment p K := by
  have factor (a b : Ray) : pairTerm (scaled c K) a b = c * pairTerm K a b := by
    by_cases h : a.tag = b.tag <;> simp [pairTerm, scaled, h, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [moment, factor, isum_mul]

private theorem moment_layer (p : List Ray) (mode : Bool) (n v : Nat) :
    moment (layer n p) (observable mode n v) = 2^n * moment p (observable (!mode) n v) := by
  rw [layer, moment_fold, pull_layer, moment_scale]


private theorem halves_eq (x y : Nat) :
    x = y ↔ low x = low y ∧ x/2 = y/2 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h, h'⟩
    simp [low, Nat.testBit_zero] at h
    omega

private theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private theorem observable_diag (n v x y : Nat) :
    observable false n v x y = if x = y then sign (binaryDot n x v) else 0 := by
  induction n generalizing x y v with
  | zero => simp [observable, delta, binaryDot, sign]
  | succ n ih =>
    simp only [observable, tensor, ih, component, Bool.false_and, Bool.false_eq_true, if_false,
      binaryDot, sign_xor]
    by_cases h : x = y
    · subst y; simp [low, Bool.and_comm]
    · have hn := fun h' => h ((halves_eq x y).mpr h')
      by_cases eq : low x = low y <;> simp_all

private theorem obs_xbit (v x y : Nat) :
    component true (low v) (low x) (low y) = if low (x ^^^ y) = low v then 1 else 0 := by
  simp only [low, Nat.testBit_xor]
  cases v.testBit 0 <;> cases x.testBit 0 <;> cases y.testBit 0 <;> decide

private theorem observable_shift (n v x y : Nat) (hv : v < 2^n) :
    observable true n v x y = if x ^^^ y = v then 1 else 0 := by
  induction n generalizing x y v with
  | zero =>
    have h : v = 0 := by omega
    subst v
    have eq : x ^^^ y = 0 ↔ x = y := by
      constructor
      · intro h
        have := congrArg (fun z => x ^^^ z) h
        simpa [← Nat.xor_assoc] using this.symm
      · rintro rfl; simp
    simp [observable, delta, eq]
  | succ n ih =>
    have h : v / 2 < 2^n := by rw [Nat.pow_succ] at hv; omega
    rw [observable, tensor, obs_xbit, ih _ _ _ h]
    simp only [halves_eq (x ^^^ y) v, Nat.xor_div_two]
    split <;> split <;> simp_all

private def start : List Ray := [⟨0,0,1⟩]
private theorem prepared (n : Nat) (a : Ray) (ha : a ∈ layer n start) :
    a.x < 2^n ∧ a.tag = 0 := by
  let valid (p : List Ray) := ∀ r ∈ p, r.x < 2^n ∧ r.tag = 0
  have fold (ids : List Nat) (hids : ∀ i ∈ ids, i < n) (p : List Ray) (hp : valid p) :
      valid (ids.foldl hstep p) := by
    induction ids generalizing p with
    | nil => exact hp
    | cons i ids ih =>
      apply ih (fun j hj => hids j (by simp [hj]))
      intro r hr
      obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp hr
      have bound := hp b hb
      have bit : 2^i < 2^n := Nat.pow_lt_pow_of_lt (by decide) (hids i (by simp))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> unfold branch forceBit <;>
        split <;> simp_all [Nat.xor_lt_two_pow]
  exact fold _ (fun _ => List.mem_range.mp) start (by
    intro r hr; simp [start] at hr; subst r; exact ⟨Nat.two_pow_pos _, rfl⟩) a ha

private theorem query_moment (n s v : Nat) (hv : v < 2^n) (f : BitVec n → BitVec n)
    (hp : promise n s f) :
    let p := layer n start
    let q := p.map (rayQuery (fun x => (f (BitVec.ofNat n x)).toNat))
    moment q (observable true n v) =
      (if v = 0 ∨ v = s then 1 else 0) * moment p (observable true n v) := by
  dsimp only
  unfold moment
  simp only [isum_map, ← isum_mul]
  apply isum_ext
  intro a ha
  apply isum_ext
  intro b hb
  have ba := prepared n a ha
  have bb := prepared n b hb
  have promiseAB := hp (BitVec.ofNat n a.x) (BitVec.ofNat n b.x)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ba.1, Nat.mod_eq_of_lt bb.1] at promiseAB
  simp only [pairTerm, rayQuery, ba.2, bb.2, Nat.zero_xor, observable_shift _ _ _ _ hv]
  by_cases hit : a.x ^^^ b.x = v
  · have same : a.x = b.x ↔ v = 0 := by
      constructor
      · intro h; simpa [h] using hit.symm
      · intro h
        have eq := congrArg (fun z => a.x ^^^ z) hit
        simpa [← Nat.xor_assoc, h] using eq.symm
    have equalLabels : (f (BitVec.ofNat n a.x)).toNat = (f (BitVec.ofNat n b.x)).toNat ↔ v = 0 ∨ v = s := by
      have inj (a b : BitVec n) : a.toNat = b.toNat ↔ a = b := ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
      rw [inj, promiseAB]
      by_cases z : v = 0 <;> simp [hit, same, z]
    by_cases keep : v = 0 ∨ v = s <;> simp [hit, keep, equalLabels]
  · simp [hit]


private def addr (a : Ray) : Basis := [a.x, a.tag]
private def amplitude (p : List Ray) (key : Basis) :=
  isum p (fun a => if addr a = key then a.amp else 0)

private theorem mem_distinct (b : Basis) (xs : List Basis) :
    b ∈ distinctBases xs ↔ b ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold distinctBases
    split <;> simp_all

private theorem distinct_nodup (xs : List Basis) : (distinctBases xs).Nodup := by
  induction xs with
  | nil => simp [distinctBases]
  | cons x xs ih => unfold distinctBases; split <;> simp_all [mem_distinct]

private theorem singletonSum (keys : List Basis) (nd : keys.Nodup) (b : Basis) (c : Int) :
    isum keys (fun k => if b = k then c else 0) = if b ∈ keys then c else 0 := by
  induction keys with
  | nil => simp [isum]
  | cons a keys ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    rw [isum_cons, ih nd']
    by_cases h : b = a <;> simp_all

private theorem collect_amplitudes (p : List Ray) (G : Basis → Int) :
    isum (distinctBases (p.map addr)) (fun k => amplitude p k * G k) =
      isum p (fun a => a.amp * G (addr a)) := by
  let keys := distinctBases (p.map addr)
  have expand (k : Basis) : amplitude p k * G k =
      isum p (fun a => if addr a = k then a.amp * G (addr a) else 0) := by
    rw [Int.mul_comm, amplitude, ← isum_mul]
    apply isum_ext
    intro a _
    by_cases eq : addr a = k <;> simp [eq, Int.mul_comm]
  simp only [expand]
  rw [isum_swap]
  apply isum_ext
  intro a ha
  rw [singletonSum _ (distinct_nodup _) _ _]
  simp [mem_distinct, List.mem_map.mpr ⟨a, ha, rfl⟩]

private theorem machine_amp (p : List Ray) (key : Basis) :
    (((p.map encode).filter (fun q => q.1 == key)).map Prod.snd).sum = amplitude p key := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : addr a = key <;>
      simp [amplitude, isum_cons, encode, addr, h, List.filter_cons] at * <;> simp [h, ih]

private def bias (law : Run) (n v : Nat) :=
  isum law (fun a => (a.weight : Int) * sign (binaryDot n a.value v))

private theorem measure_bias (p : List Ray) (calls den n v : Nat) :
    bias (CandidateMachine.measure (p.map encode) 0 calls den) n v =
      moment p (observable false n v) := by
  unfold bias CandidateMachine.measure
  simp only [isum_map, machine_amp, Nat.pow_two, Int.natAbs_mul_self, Int.mul_assoc, List.map_map]
  change isum (distinctBases (p.map addr)) (fun k => amplitude p k *
    (amplitude p k * sign (binaryDot n k[0]! v))) = _
  rw [collect_amplitudes]
  apply isum_ext
  intro a _
  simp only [addr, List.getElem!_cons_zero]
  change a.amp * (amplitude p (addr a) * sign (binaryDot n a.x v)) = _
  rw [Int.mul_comm (amplitude ..), amplitude, ← isum_mul, ← isum_mul]
  apply isum_ext
  intro b _
  by_cases same : a.x = b.x <;> by_cases label : a.tag = b.tag <;>
    simp [addr, pairTerm, observable_diag, same, label, Ne.symm, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private def finalPaths (n : Nat) (f : BitVec n → BitVec n) :=
  layer n ((layer n start).map (rayQuery (fun x => (f (BitVec.ofNat n x)).toNat)))

private theorem block_measure (n : Nat) (f : BitVec n → BitVec n) :
    block_FourierRow n f = CandidateMachine.measure ((finalPaths n f).map encode) 0 1 (2^(n+n)) := by
  unfold block_FourierRow block gates_FourierRow finalPaths layer
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  change CandidateMachine.measure _ _ _ _ = _
  congr 1
  · change ((List.range n).map (Gate.h 0)).foldl _ (advance _ (((List.range n).map (Gate.h 0)).foldl _ (start.map encode)) _) = _
    rw [encode_layer, encode_query, encode_layer]
  · simp [List.countP_map, Function.comp_def]
  · simp [List.countP_map, Function.comp_def]

private theorem zero_dot (n v : Nat) : binaryDot n 0 v = false := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [binaryDot, ih]

private theorem fourier_bias (n s v : Nat) (hv : v < 2^n) (f : BitVec n → BitVec n)
    (hp : promise n s f) :
    bias (block_FourierRow n f) n v = if v = 0 ∨ v = s then (2 : Int)^(n+n) else 0 := by
  rw [block_measure, measure_bias]
  unfold finalPaths
  rw [moment_layer]
  change _ * moment _ (observable true n v) = _
  rw [query_moment n s v hv f hp, moment_layer]
  have base : moment start (observable false n v) = 1 := by
    simp [moment, start, isum, pairTerm, observable_diag, zero_dot, sign]
  change _ * (_ * (_ * moment start (observable false n v))) = _
  rw [base, show (2 : Int)^(n+n) = 2^n * 2^n from by
    exact_mod_cast Nat.pow_add 2 n n]
  split <;> simp


private theorem bias_counts (law : Run) (n v : Nat) :
    bias law n v =
      2 * (expectation law (fun y => (!(binaryDot n y v)).toNat) : Int) -
          (expectation law (fun _ => 1) : Int) := by
  induction law with
  | nil => rfl
  | cons a law ih =>
    simp only [bias, expectation, total_cons, isum_cons, Int.natCast_add] at *
    rw [ih]
    cases h : binaryDot n a.value v <;> simp [sign, h] <;> omega

theorem correct : Correct := by
  apply correct_of_row_weights
  intro n s f hn hs hp
  let H := 2^(n+n-1)
  have scale : 2 * H = 2^(n+n) := by
    change 2 * 2^(n+n-1) = _
    conv => rhs; rw [show n+n = (n+n-1)+1 by omega, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have normalized := fourier_bias n s 0 (Nat.two_pow_pos n) f hp
  rw [bias_counts] at normalized
  simp only [binaryDot_zero, Bool.not_false, Bool.toNat_true, true_or, if_true] at normalized
  have norm : expectation (block_FourierRow n f) (fun _ => 1) = 2*H := by
    rw [scale]
    exact_mod_cast (show (expectation (block_FourierRow n f) (fun _ => 1) : Int) = 2^(n+n) by omega)
  refine ⟨H, scale, norm, ?_, ?_⟩
  · have keep := fourier_bias n s s hs f hp
    rw [bias_counts, norm] at keep
    simp only [or_true, if_true] at keep
    have d : (2 : Int)^(n+n) = 2*(H : Int) := by exact_mod_cast scale.symm
    rw [d] at keep
    omega
  · intro v hv nz ne
    have balanced := fourier_bias n s v hv f hp
    rw [bias_counts, norm, if_neg (not_or.mpr ⟨nz, ne⟩)] at balanced
    omega

set_option maxRecDepth 8000 in
theorem resources_verified : ResourceBounds := by
  refine ⟨256, 1, by decide, ?_⟩
  intro n s f hn _ _ _
  have widths : max 1 n = n := Nat.max_eq_right hn
  simp only [widths, hn, Nat.le_refl, true_and]
  unfold execution
  apply costs_spend
  apply costs_draws
  intro rows hrows
  apply costs_spend
  apply costs_finish
  have runtime := elimination_time n rows
  rw [hrows] at runtime
  cases n with
  | zero => omega
  | succ k =>
    simp [gates_FourierRow, timeBound, spaceBound, Nat.max_le]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at runtime ⊢
    <;> simp only [Nat.mul_left_comm k 2, Nat.mul_left_comm k 8] at runtime ⊢ <;> omega

theorem verified : Solves := ⟨correct, resources_verified⟩
