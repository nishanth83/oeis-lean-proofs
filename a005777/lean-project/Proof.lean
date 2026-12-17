import OMAStatements.S_oeis_a005777

-- Problem: A005777: placements of n - 1 non-attacking rooks on the n x n cyclic 4-diagonal board.
-- Credit: @nishanth83 (Nishanth Ulhas Nair)
-- Proof of Kotesovec's conjectured generating function.
-- Reading a placement column by column, the row offset used in each column (one of 0..3, or none
-- for the single empty column) is checked by an 8-state automaton that remembers which of the next
-- three rows are already taken. Rotating the empty column to the front gives
-- a(n+1) = (n+1) * tr(B A^n) for n >= 3, with 8 x 8 transfer matrices A, B.
-- The matrix chi(A) = (A - 1)(A^3 - A^2 - A - 1)^2 has a single nonzero entry, which A fixes and
-- B kills under the trace, so u(k) = tr(B A^k) satisfies the recurrence with characteristic
-- polynomial chi. Multiplying out against (1 - X)^2 (1 - X - X^2 - X^3)^3 then leaves only the
-- first 15 coefficients, which are checked directly.

namespace A005777Proof

open OMA.S_oeis_a005777
open Fin.NatCast Fin.CommRing

/-! ## The occupancy automaton -/

/-- A row label: the offset `s` of the rook in that row (column `i + s`), or `none` for an empty row. -/
abbrev L := Option (Fin 4)

/-- Occupancy of columns `i, i+1, i+2` by the three previous rows. -/
abbrev St := Bool × Bool × Bool

/-- Occupancy of columns `i, i+1, i+2` given the labels of rows `i-3, i-2, i-1`. -/
def occOf (x3 x2 x1 : L) : St :=
  (decide (x1 = some 1 ∨ x2 = some 2 ∨ x3 = some 3),
   decide (x1 = some 2 ∨ x2 = some 3),
   decide (x1 = some 3))

/-- The label `ℓ` of row `i` collides with one of the rows `i-3, i-2, i-1`. -/
def bad (x3 x2 x1 ℓ : L) : Prop :=
  ∃ t : Fin 4, ℓ = some t ∧
    ((∃ s : Fin 4, x1 = some s ∧ s.val = t.val + 1) ∨
     (∃ s : Fin 4, x2 = some s ∧ s.val = t.val + 2) ∨
     (∃ s : Fin 4, x3 = some s ∧ s.val = t.val + 3))

instance (x3 x2 x1 ℓ : L) : Decidable (bad x3 x2 x1 ℓ) := by unfold bad; infer_instance

/-- One step of the automaton. -/
def step : St → L → Option St
  | (_, b1, b2), none => some (b1, b2, false)
  | (b0, b1, b2), some t =>
    match t with
    | 0 => if b0 then none else some (b1, b2, false)
    | 1 => if b1 then none else some (true, b2, false)
    | 2 => if b2 then none else some (b1, true, false)
    | 3 => some (b1, b2, true)

lemma step_occOf : ∀ x3 x2 x1 ℓ : L,
    step (occOf x3 x2 x1) ℓ = if bad x3 x2 x1 ℓ then none else some (occOf x2 x1 ℓ) := by
  decide

lemma step_forget : ∀ (O : St) (x3 x2 x1 : L) (O' : St),
    ((step O x3).bind (fun P => step P x2)).bind (fun P => step P x1) = some O' →
      O' = occOf x3 x2 x1 := by
  decide

/-- Running the automaton along a list of labels. -/
def run : St → List L → Option St
  | O, [] => some O
  | O, ℓ :: l => (step O ℓ).bind (fun P => run P l)

lemma run_append (O : St) (l₁ l₂ : List L) :
    run O (l₁ ++ l₂) = (run O l₁).bind (fun P => run P l₂) := by
  induction l₁ generalizing O with
  | nil => simp [run]
  | cons ℓ l ih =>
    simp only [List.cons_append, run]
    cases step O ℓ <;> simp [ih]

/-! ## Transfer matrices -/

/-- `A O O'` counts the rook offsets taking state `O` to `O'`. -/
def A : Matrix St St ℕ := fun O O' => ∑ t : Fin 4, if step O (some t) = some O' then 1 else 0

/-- `B O O'` records the empty row. -/
def B : Matrix St St ℕ := fun O O' => if step O none = some O' then 1 else 0

lemma count_runs (k : ℕ) (O O' : St) :
    (∑ h : Fin k → Fin 4, if run O (List.ofFn (fun i => some (h i))) = some O' then 1 else 0)
      = (A ^ k) O O' := by
  induction k generalizing O with
  | zero =>
    simp [run, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 4)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, run]
    simp only [A, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rcases hs : step O (some t) with _ | P
    · simp
    · simp only [Option.bind_some]
      rw [Finset.sum_eq_single P]
      · simp [ih]
      · intro b _ hb; simp [Ne.symm hb]
      · simp

/-! ## Cyclic labellings -/

section Cyclic

variable {n : ℕ}

/-- The occupancy seen by row `i` of a cyclic labelling. -/
def occ (f : Fin (n + 1) → L) (i : Fin (n + 1)) : St := occOf (f (i - 3)) (f (i - 2)) (f (i - 1))

/-- Row `i` collides with one of the three rows before it. -/
def badAt (f : Fin (n + 1) → L) (i : Fin (n + 1)) : Prop := bad (f (i - 3)) (f (i - 2)) (f (i - 1)) (f i)

instance (f : Fin (n + 1) → L) (i : Fin (n + 1)) : Decidable (badAt f i) := by
  unfold badAt; infer_instance

/-- No row collides with the three rows before it. -/
def LocalOK (f : Fin (n + 1) → L) : Prop := ∀ i, ¬ badAt f i

instance (f : Fin (n + 1) → L) : Decidable (LocalOK f) := by unfold LocalOK badAt; infer_instance

/-- The first `k` labels, rows indexed by natural numbers. -/
def pre (f : Fin (n + 1) → L) (k : ℕ) : List L := (List.range k).map (fun j : ℕ => f (j : Fin (n + 1)))

lemma run_pre (f : Fin (n + 1) → L) (k : ℕ) :
    run (occ f 0) (pre f k) =
      if (∀ j < k, ¬ badAt f (j : Fin (n + 1))) then some (occ f (k : Fin (n + 1))) else none := by
  induction k with
  | zero => simp [pre, run]
  | succ k ih =>
    have hpre : pre f (k + 1) = pre f k ++ [f (k : Fin (n + 1))] := by
      simp [pre, List.range_succ]
    have e3 : ((k + 1 : ℕ) : Fin (n + 1)) - 3 = (k : Fin (n + 1)) - 2 := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : Fin (n + 1)) - 2 = (k : Fin (n + 1)) - 1 := by push_cast; ring
    have e1 : ((k + 1 : ℕ) : Fin (n + 1)) - 1 = (k : Fin (n + 1)) := by push_cast; ring
    by_cases hk : ∀ j < k, ¬ badAt f (j : Fin (n + 1))
    · rw [hpre, run_append, ih, if_pos hk, Option.bind_some]
      simp only [run, occ]
      rw [step_occOf]
      by_cases hb : badAt f (k : Fin (n + 1))
      · have : ¬ ∀ j < k + 1, ¬ badAt f (j : Fin (n + 1)) := fun h => h k (by omega) hb
        rw [if_neg this]
        simp only [badAt] at hb
        simp [hb]
      · have : ∀ j < k + 1, ¬ badAt f (j : Fin (n + 1)) := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact hk j h
          · subst h; exact hb
        rw [if_pos this]
        simp only [badAt] at hb
        have f3 : (k : Fin (n + 1)) + 1 - 3 = k - 2 := by ring
        have f2 : (k : Fin (n + 1)) + 1 - 2 = k - 1 := by ring
        simp [hb, occ, e3, e2, e1, f3, f2]
    · have : ¬ ∀ j < k + 1, ¬ badAt f (j : Fin (n + 1)) := fun h => hk (fun j hj => h j (by omega))
      rw [hpre, run_append, ih, if_neg hk, if_neg this]
      rfl

lemma ofFn_eq_pre (f : Fin (n + 1) → L) : List.ofFn f = pre f (n + 1) := by
  apply List.ext_getElem
  · simp [pre]
  · intro i h1 h2
    simp only [pre, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    congr 1
    ext
    simp only [List.length_ofFn] at h1
    simp [Fin.val_natCast, Nat.mod_eq_of_lt h1]

lemma localOK_iff (f : Fin (n + 1) → L) :
    LocalOK f ↔ ∀ j < n + 1, ¬ badAt f (j : Fin (n + 1)) := by
  constructor
  · intro h j _; exact h _
  · intro h i
    have := h i.val i.isLt
    rwa [Fin.cast_val_eq_self] at this

lemma closed_forces (hn : 2 ≤ n) (f : Fin (n + 1) → L) (O O' : St)
    (h : run O (List.ofFn f) = some O') : O' = occ f 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsplit : pre f (m + 3) = pre f m ++
      [f (m : Fin (m + 3)), f ((m + 1 : ℕ) : Fin (m + 3)), f ((m + 2 : ℕ) : Fin (m + 3))] := by
    simp [pre, List.range_succ]
  rw [ofFn_eq_pre, hsplit, run_append] at h
  rcases hr : run O (pre f m) with _ | P
  · simp [hr] at h
  · rw [hr, Option.bind_some] at h
    have hO' := step_forget P _ _ _ O' (by simpa [run, Option.bind_assoc] using h)
    have hN : ((m + 3 : ℕ) : Fin (m + 3)) = 0 := Fin.natCast_self _
    push_cast at hN
    have c3 : (0 : Fin (m + 3)) - 3 = (m : Fin (m + 3)) := by linear_combination (-1 : Fin (m + 3)) * hN
    have c2 : (0 : Fin (m + 3)) - 2 = (m : Fin (m + 3)) + 1 := by
      linear_combination (-1 : Fin (m + 3)) * hN
    have c1 : (0 : Fin (m + 3)) - 1 = (m : Fin (m + 3)) + 2 := by
      linear_combination (-1 : Fin (m + 3)) * hN
    rw [hO', occ, c3, c2, c1]

lemma closed_sum (hn : 2 ≤ n) (f : Fin (n + 1) → L) :
    (∑ O : St, if run O (List.ofFn f) = some O then 1 else 0) = if LocalOK f then 1 else 0 := by
  have hfull := run_pre f (n + 1)
  rw [← ofFn_eq_pre, Fin.natCast_self (n + 1)] at hfull
  rw [Finset.sum_eq_single (occ f 0)]
  · by_cases h : LocalOK f
    · rw [if_pos ((localOK_iff f).mp h)] at hfull
      rw [hfull, if_pos rfl, if_pos h]
    · rw [if_neg (fun h' => h ((localOK_iff f).mpr h'))] at hfull
      rw [hfull, if_neg h]
      simp
  · intro O _ hO
    by_cases hr : run O (List.ofFn f) = some O
    · exact absurd (closed_forces hn f O O hr) hO
    · rw [if_neg hr]
  · simp

/-- Labellings whose only empty row is row `0`. -/
lemma count_E0 (hn : 2 ≤ n) :
    (∑ h : Fin n → Fin 4, if LocalOK (Fin.cons (none : L) (fun i => some (h i)) : Fin (n + 1) → L)
        then 1 else 0) = Matrix.trace (B * A ^ n) := by
  simp_rw [← closed_sum hn, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, B]
  apply Finset.sum_congr rfl
  intro O _
  obtain ⟨b0, b1, b2⟩ := O
  rw [Finset.sum_eq_single (b1, b2, false)]
  · rw [← count_runs]
    simp only [run, step, Option.bind_some, if_true]
    simp only [if_pos rfl, one_mul]
    first
    | rfl
    | (apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp_all [run, step])
  · intro P _ hP; simp [step, Ne.symm hP]
  · simp

/-- Exactly one empty row. -/
def OneNone (f : Fin (n + 1) → L) : Prop := (Finset.univ.filter (fun i => f i = none)).card = 1

instance (f : Fin (n + 1) → L) : Decidable (OneNone f) := by unfold OneNone; infer_instance

/-- The empty row is exactly `r`. -/
def NoneAt (r : Fin (n + 1)) (f : Fin (n + 1) → L) : Prop := f r = none ∧ ∀ i, i ≠ r → f i ≠ none

instance (r : Fin (n + 1)) (f : Fin (n + 1) → L) : Decidable (NoneAt r f) := by
  unfold NoneAt; infer_instance

lemma oneNone_iff (f : Fin (n + 1) → L) :
    (if LocalOK f ∧ OneNone f then 1 else 0) =
      ∑ r : Fin (n + 1), (if LocalOK f ∧ NoneAt r f then 1 else 0) := by
  by_cases h1 : OneNone f
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
    have hmem : ∀ i, f i = none ↔ i = r := by
      intro i
      have := congrArg (i ∈ ·) hr
      simpa using this
    have hN : ∀ r', NoneAt r' f ↔ r' = r := by
      intro r'
      constructor
      · rintro ⟨h, _⟩; exact (hmem r').mp h
      · rintro rfl; exact ⟨(hmem r').mpr rfl, fun i hi h => hi ((hmem i).mp h)⟩
    simp only [hN, h1, and_true]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · have hN : ∀ r', ¬ NoneAt r' f := by
      rintro r' ⟨h, h'⟩
      apply h1
      rw [OneNone, Finset.card_eq_one]
      refine ⟨r', ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi; by_contra hne; exact h' i hne hi
      · rintro rfl; exact h
    simp [h1, hN]

lemma localOK_rotate (f : Fin (n + 1) → L) (r : Fin (n + 1)) :
    LocalOK (fun i => f (i + r)) ↔ LocalOK f := by
  have key : ∀ i, badAt (fun i => f (i + r)) i ↔ badAt f (i + r) := by
    intro i
    simp only [badAt]
    rw [show i - 3 + r = i + r - 3 by ring, show i - 2 + r = i + r - 2 by ring,
      show i - 1 + r = i + r - 1 by ring]
  constructor
  · intro h i
    have := h (i - r)
    rwa [key, sub_add_cancel] at this
  · intro h i
    rw [key]
    exact h _

lemma noneAt_rotate (f : Fin (n + 1) → L) (r : Fin (n + 1)) :
    NoneAt 0 (fun i => f (i + r)) ↔ NoneAt r f := by
  simp only [NoneAt, zero_add]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i hi => ?_⟩
    have := h (i - r) (by intro he; apply hi; rw [sub_eq_zero] at he; exact he)
    rwa [sub_add_cancel] at this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i hi => h _ (fun he => hi ?_)⟩
    have := congrArg (· - r) he
    simpa using this

/-- The rotation `f ↦ f (· + r)`. -/
def rot (r : Fin (n + 1)) : (Fin (n + 1) → L) ≃ (Fin (n + 1) → L) where
  toFun f := fun i => f (i + r)
  invFun g := fun i => g (i - r)
  left_inv f := by funext i; simp
  right_inv g := by funext i; simp

lemma sum_noneAt (r : Fin (n + 1)) :
    (∑ f : Fin (n + 1) → L, if LocalOK f ∧ NoneAt r f then 1 else 0) =
      ∑ f : Fin (n + 1) → L, if LocalOK f ∧ NoneAt 0 f then 1 else 0 := by
  conv_rhs => rw [← (rot r).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  simp only [rot, Equiv.coe_fn_mk, localOK_rotate, noneAt_rotate]

lemma sum_noneAt_zero :
    (∑ f : Fin (n + 1) → L, if LocalOK f ∧ NoneAt 0 f then 1 else 0) =
      ∑ h : Fin n → Fin 4,
        if LocalOK (Fin.cons (none : L) (fun i => some (h i)) : Fin (n + 1) → L) then 1 else 0 := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => L)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_option]
  have hsome : ∀ (a : Fin 4) (t : Fin n → L),
      ¬ NoneAt 0 (Fin.cons (some a) t : Fin (n + 1) → L) := by
    rintro a t ⟨h, _⟩; simp at h
  simp only [hsome, and_false, if_false, Finset.sum_const_zero, add_zero]
  -- functions `t : Fin n → L` with no `none` are `some ∘ h`
  let emb : (Fin n → Fin 4) ↪ (Fin n → L) :=
    ⟨fun h i => some (h i), by
      intro a b hab; funext i; have := congrFun hab i; simpa using this⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro h _
    have hN : NoneAt 0 (Fin.cons (none : L) (fun i => some (h i)) : Fin (n + 1) → L) := by
      refine ⟨rfl, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp
    show (if LocalOK (Fin.cons (none : L) (fun i => some (h i)) : Fin (n + 1) → L) ∧
        NoneAt 0 (Fin.cons (none : L) (fun i => some (h i)) : Fin (n + 1) → L) then 1 else 0) = _
    by_cases hl : LocalOK (Fin.cons (none : L) (fun i => some (h i)) : Fin (n + 1) → L)
    · rw [if_pos ⟨hl, hN⟩, if_pos hl]
    · rw [if_neg (fun h' => hl h'.1), if_neg hl]
  · intro y _ hy
    have : ¬ NoneAt 0 (Fin.cons (none : L) y : Fin (n + 1) → L) := by
      rintro ⟨_, h⟩
      apply hy
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun i => (y i).getD 0, ?_⟩
      funext i
      have := h i.succ (Fin.succ_ne_zero i)
      simp only [Fin.cons_succ] at this
      show some ((y i).getD 0) = y i
      cases hy' : y i with
      | none => exact absurd hy' this
      | some a => rfl
    have hc : ¬ (LocalOK (Fin.cons (none : L) y : Fin (n + 1) → L) ∧
        NoneAt 0 (Fin.cons (none : L) y : Fin (n + 1) → L)) := fun h' => this h'.2
    first | exact if_neg hc | simp [hc] | exact (ite_eq_right_iff.mpr (fun h' => absurd h' hc))

lemma count_oneNone (hn : 2 ≤ n) :
    (∑ f : Fin (n + 1) → L, if LocalOK f ∧ OneNone f then 1 else 0) =
      (n + 1) * Matrix.trace (B * A ^ n) := by
  simp_rw [oneNone_iff]
  rw [Finset.sum_comm]
  simp_rw [sum_noneAt, sum_noneAt_zero, count_E0 hn]
  simp

end Cyclic

/-! ## Rook placements as labellings -/

section Rooks

variable {n : ℕ}

/-- No two rooks share a column. -/
def Valid (f : Fin (n + 1) → L) : Prop :=
  ∀ i j : Fin (n + 1), ∀ s t : Fin 4, f i = some s → f j = some t →
    i + ((s.val : ℕ) : Fin (n + 1)) = j + ((t.val : ℕ) : Fin (n + 1)) → i = j

lemma val_cast_small (hn : 3 ≤ n) (k : ℕ) (hk : k < 4) : ((k : ℕ) : Fin (n + 1)).val = k := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma lit_ne_zero (hn : 3 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 4) : ((k : ℕ) : Fin (n + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [val_cast_small hn k hk] at this
  simp at this
  omega

lemma valid_iff (hn : 3 ≤ n) (f : Fin (n + 1) → L) : Valid f ↔ LocalOK f := by
  constructor
  · intro hv i hb
    simp only [badAt, bad] at hb
    obtain ⟨t, ht, hx⟩ := hb
    have key : ∀ d : ℕ, 1 ≤ d → d < 4 → ∀ s : Fin 4, f (i - ((d : ℕ) : Fin (n + 1))) = some s →
        s.val = t.val + d → False := by
      intro d hd1 hd4 s hs hst
      have := hv _ _ s t hs ht (by
        rw [show ((s.val : ℕ) : Fin (n + 1)) = ((t.val : ℕ) : Fin (n + 1)) + ((d : ℕ) : Fin (n + 1)) by
          rw [hst]; push_cast; ring]
        ring)
      exact lit_ne_zero hn d hd1 hd4 (by linear_combination -this)
    rcases hx with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · exact key 1 le_rfl (by norm_num) s (by simpa using hs) hst
    · exact key 2 (by norm_num) (by norm_num) s (by simpa using hs) hst
    · exact key 3 (by norm_num) (by norm_num) s (by simpa using hs) hst
  · intro hl i j s t hs ht he
    by_contra hij
    have viol : ∀ (a b : Fin (n + 1)) (u v : Fin 4) (d : ℕ), f a = some u → f b = some v →
        u.val = v.val + d → b = a + ((d : ℕ) : Fin (n + 1)) → 1 ≤ d → d < 4 → False := by
      intro a b u v d hu hv huv hab hd1 hd4
      apply hl b
      simp only [badAt, bad]
      refine ⟨v, hv, ?_⟩
      have hba : b - ((d : ℕ) : Fin (n + 1)) = a := by rw [hab]; ring
      interval_cases d
      · left; exact ⟨u, by rw [← hu, ← hba]; simp, huv⟩
      · right; left; exact ⟨u, by rw [← hu, ← hba]; simp, huv⟩
      · right; right; exact ⟨u, by rw [← hu, ← hba]; simp, huv⟩
    rcases Nat.lt_or_ge s.val t.val with hlt | hle
    swap
    · have hd : j = i + (((s.val - t.val : ℕ)) : Fin (n + 1)) := by
        have : ((s.val : ℕ) : Fin (n + 1)) = ((t.val : ℕ) : Fin (n + 1)) +
            ((s.val - t.val : ℕ) : Fin (n + 1)) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [this] at he
        linear_combination -he
      rcases Nat.eq_zero_or_pos (s.val - t.val) with h0 | hpos
      · apply hij; rw [hd, h0]; simp
      · exact viol i j s t _ hs ht (by omega) hd hpos (by omega)
    · have hd : i = j + (((t.val - s.val : ℕ)) : Fin (n + 1)) := by
        have : ((t.val : ℕ) : Fin (n + 1)) = ((s.val : ℕ) : Fin (n + 1)) +
            ((t.val - s.val : ℕ) : Fin (n + 1)) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [this] at he
        linear_combination he
      exact viol j i t s _ ht hs (by omega) hd (by omega) (by omega)

/-- The rooks of a labelling. -/
def cells (f : Fin (n + 1) → L) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter (fun p => ∃ s : Fin 4, f p.1 = some s ∧ p.2 = p.1 + ((s.val : ℕ) : Fin (n + 1)))

/-- The offset of a cell, capped at 3. -/
def offOf (p : Fin (n + 1) × Fin (n + 1)) : Fin 4 := ⟨min (p.2 - p.1).val 3, by omega⟩

lemma mem_board_iff (p : Fin (n + 1) × Fin (n + 1)) : p ∈ board (n + 1) ↔ (p.2 - p.1).val < 4 := by
  simp only [board, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Fin.coe_sub]
  have := p.1.isLt
  rw [show p.2.val + (n + 1) - p.1.val = (n + 1 - p.1.val) + p.2.val by omega]

lemma board_eq (hn : 3 ≤ n) {p : Fin (n + 1) × Fin (n + 1)} (hp : p ∈ board (n + 1)) :
    p.2 = p.1 + (((offOf p).val : ℕ) : Fin (n + 1)) := by
  rw [mem_board_iff] at hp
  have h1 : (offOf p).val = (p.2 - p.1).val := by simp [offOf]; omega
  have h2 : (((offOf p).val : ℕ) : Fin (n + 1)) = p.2 - p.1 := by
    ext; rw [val_cast_small hn _ (offOf p).isLt, h1]
  rw [h2]; ring

lemma offOf_cell (hn : 3 ≤ n) (i : Fin (n + 1)) (s : Fin 4) :
    offOf (i, i + ((s.val : ℕ) : Fin (n + 1))) = s := by
  ext
  simp only [offOf, add_sub_cancel_left]
  rw [val_cast_small hn _ s.isLt]
  omega

lemma cast_inj (hn : 3 ≤ n) {s t : Fin 4}
    (h : ((s.val : ℕ) : Fin (n + 1)) = ((t.val : ℕ) : Fin (n + 1))) : s = t := by
  have := congrArg Fin.val h
  rw [val_cast_small hn _ s.isLt, val_cast_small hn _ t.isLt] at this
  exact Fin.ext this

lemma cells_sub (hn : 3 ≤ n) (f : Fin (n + 1) → L) : cells f ⊆ board (n + 1) := by
  intro p hp
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨s, _, hs⟩ := hp
  rw [mem_board_iff, hs, add_sub_cancel_left, val_cast_small hn _ s.isLt]
  exact s.isLt

lemma cells_rook (hn : 3 ≤ n) (f : Fin (n + 1) → L) (hv : Valid f) : IsRookPlacement (cells f) := by
  have row : ∀ p ∈ cells f, ∀ q ∈ cells f, p.1 = q.1 → p = q := by
    intro p hp q hq h
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨t, ht, hqt⟩ := hq
    rw [h, ht] at hs
    cases hs
    exact Prod.ext h (by rw [hps, hqt, h])
  refine ⟨row, fun p hp q hq h => row p hp q hq ?_⟩
  have hp' := hp; have hq' := hq
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
  obtain ⟨s, hs, hps⟩ := hp'
  obtain ⟨t, ht, hqt⟩ := hq'
  exact hv _ _ s t hs ht (by rw [← hps, ← hqt, h])

lemma card_cells (f : Fin (n + 1) → L) :
    (cells f).card = (Finset.univ.filter (fun i => f i ≠ none)).card := by
  have hinj : Set.InjOn Prod.fst (cells f : Set (Fin (n + 1) × Fin (n + 1))) := by
    intro p hp q hq h
    simp only [cells, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨t, ht, hqt⟩ := hq
    rw [h, ht] at hs
    cases hs
    exact Prod.ext h (by rw [hps, hqt, h])
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext i
  simp only [cells, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨s, hs, _⟩, rfl⟩; simp [hs]
  · intro h
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨(i, i + ((s.val : ℕ) : Fin (n + 1))), ⟨s, hs, rfl⟩, rfl⟩

lemma oneNone_iff_card (f : Fin (n + 1) → L) : OneNone f ↔ (cells f).card = n := by
  rw [card_cells, OneNone]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => f i = none)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  simp only [ne_eq]
  omega

/-- The labelling of a rook placement. -/
noncomputable def fOf (S : Finset (Fin (n + 1) × Fin (n + 1))) (i : Fin (n + 1)) : L :=
  if h : ∃ p ∈ S, p.1 = i then some (offOf h.choose) else none

lemma fOf_some {S : Finset (Fin (n + 1) × Fin (n + 1))} (hS : IsRookPlacement S) {p} (hp : p ∈ S) :
    fOf S p.1 = some (offOf p) := by
  have h : ∃ q ∈ S, q.1 = p.1 := ⟨p, hp, rfl⟩
  rw [fOf, dif_pos h]
  have := h.choose_spec
  rw [hS.1 _ this.1 _ hp this.2]

lemma fOf_eq_some {S : Finset (Fin (n + 1) × Fin (n + 1))} {i : Fin (n + 1)} {s : Fin 4}
    (h : fOf S i = some s) : ∃ p ∈ S, p.1 = i ∧ offOf p = s := by
  rw [fOf] at h
  split_ifs at h with h'
  · cases h
    exact ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2, rfl⟩

lemma cells_fOf (hn : 3 ≤ n) {S : Finset (Fin (n + 1) × Fin (n + 1))} (hS : IsRookPlacement S)
    (hB : S ⊆ board (n + 1)) : cells (fOf S) = S := by
  ext p
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, hp⟩
    obtain ⟨q, hq, hq1, hqs⟩ := fOf_eq_some hs
    have := board_eq hn (hB hq)
    have : q = p := Prod.ext hq1 (by rw [this, hp, hq1, hqs])
    rw [← this]; exact hq
  · intro hp
    exact ⟨offOf p, fOf_some hS hp, board_eq hn (hB hp)⟩

lemma fOf_cells (hn : 3 ≤ n) (f : Fin (n + 1) → L) : fOf (cells f) = f := by
  funext i
  cases hf : f i with
  | none =>
    rw [fOf, dif_neg]
    rintro ⟨p, hp, rfl⟩
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨s, hs, _⟩ := hp
    rw [hf] at hs; cases hs
  | some s =>
    have hp : (i, i + ((s.val : ℕ) : Fin (n + 1))) ∈ cells f := by
      simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, hf, rfl⟩
    have hex : ∃ p ∈ cells f, p.1 = i := ⟨_, hp, rfl⟩
    rw [fOf, dif_pos hex]
    have hspec := hex.choose_spec
    generalize hex.choose = q at hspec ⊢
    obtain ⟨hq, hq1⟩ := hspec
    rw [cells, Finset.mem_filter] at hq
    obtain ⟨_, s', hs', hq2⟩ := hq
    rw [hq1, hf] at hs'
    cases hs'
    congr 1
    rw [show q = (i, i + ((s.val : ℕ) : Fin (n + 1))) from Prod.ext hq1 (by rw [hq2, hq1])]
    exact offOf_cell hn i s

end Rooks

/-! ## Counting rook placements -/

section Count

variable {n : ℕ}

lemma a_succ (n : ℕ) : a (n + 1) = (((board (n + 1)).powersetCard n).filter IsRookPlacement).card := rfl

open Classical in
lemma a_eq_valid (hn : 3 ≤ n) :
    a (n + 1) = (Finset.univ.filter (fun f : Fin (n + 1) → L => Valid f ∧ OneNone f)).card := by
  rw [a_succ]
  apply Finset.card_nbij' fOf cells
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hS
    obtain ⟨⟨hB, hc⟩, hR⟩ := hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · intro i j s t hs ht he
      obtain ⟨p, hp, hp1, hps⟩ := fOf_eq_some hs
      obtain ⟨q, hq, hq1, hqt⟩ := fOf_eq_some ht
      have e1 := board_eq hn (hB hp)
      have e2 := board_eq hn (hB hq)
      have : p = q := hR.2 _ hp _ hq (by rw [e1, e2, hp1, hq1, hps, hqt, he])
      rw [← hp1, ← hq1, this]
    · rw [oneNone_iff_card, cells_fOf hn hR hB, hc]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf
    obtain ⟨hv, ho⟩ := hf
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq]
    exact ⟨⟨cells_sub hn f, (oneNone_iff_card f).mp ho⟩, cells_rook hn f hv⟩
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hS
    exact cells_fOf hn hS.2 hS.1.1
  · intro f _
    exact fOf_cells hn f

lemma a_formula (hn : 3 ≤ n) : a (n + 1) = (n + 1) * Matrix.trace (B * A ^ n) := by
  rw [a_eq_valid hn, ← count_oneNone (by omega : 2 ≤ n), Finset.card_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : LocalOK f ∧ OneNone f
  · rw [if_pos h, if_pos ⟨(valid_iff hn f).mpr h.1, h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨(valid_iff hn f).mp h'.1, h'.2⟩)]

lemma a_one : a 1 = 1 := by decide
lemma a_two : a 2 = 4 := by decide
lemma a_three : a 3 = 18 := by decide

end Count

/-! ## The recurrence -/

section Rec

/-- An index for the states. -/
def enc : St → ℕ
  | (b0, b1, b2) => b0.toNat + 2 * b1.toNat + 4 * b2.toNat

/-- A matrix given by a table. -/
def lit (l : List (List ℤ)) : Matrix St St ℤ :=
  Matrix.of fun O O' => (l.getD (enc O) []).getD (enc O') 0

def Az : Matrix St St ℤ := A.map (Nat.cast : ℕ → ℤ)
def Bz : Matrix St St ℤ := B.map (Nat.cast : ℕ → ℤ)

lemma Az_eq : Az = lit [[1, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1]] := by decide
lemma Bz_eq : Bz = lit [[1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]] := by decide

lemma P2 : Az ^ 2 = lit [[1, 3, 3, 2, 2, 1, 1, 0], [0, 2, 2, 2, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1, 0], [0, 0, 0, 2, 0, 1, 1, 0], [0, 1, 0, 3, 0, 2, 0, 1], [0, 0, 0, 2, 0, 1, 0, 1], [0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  rw [pow_two, Az_eq]; decide
lemma P3 : Az ^ 3 = lit [[1, 7, 6, 9, 4, 5, 3, 1], [0, 4, 3, 7, 2, 4, 2, 1], [0, 2, 2, 6, 1, 3, 2, 1], [0, 0, 0, 4, 0, 2, 1, 1], [0, 1, 1, 5, 1, 3, 2, 1], [0, 0, 0, 3, 0, 2, 1, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  rw [pow_succ, P2, Az_eq]; decide
lemma P4 : Az ^ 4 = lit [[1, 14, 12, 27, 8, 15, 9, 4], [0, 7, 6, 18, 4, 10, 6, 3], [0, 4, 3, 14, 2, 8, 4, 3], [0, 0, 0, 7, 0, 4, 2, 2], [0, 2, 2, 12, 1, 6, 4, 3], [0, 0, 0, 6, 0, 3, 2, 2], [0, 0, 0, 4, 0, 2, 1, 2], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  rw [pow_succ, P3, Az_eq]; decide
lemma P5 : Az ^ 5 = lit [[1, 27, 23, 71, 15, 39, 23, 13], [0, 13, 11, 44, 7, 24, 14, 9], [0, 7, 6, 31, 4, 17, 10, 7], [0, 0, 0, 13, 0, 7, 4, 4], [0, 4, 3, 25, 2, 14, 7, 7], [0, 0, 0, 11, 0, 6, 3, 4], [0, 0, 0, 7, 0, 4, 2, 3], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  rw [pow_succ, P4, Az_eq]; decide
lemma P6 : Az ^ 6 = lit [[1, 51, 43, 171, 28, 94, 54, 36], [0, 24, 20, 100, 13, 55, 31, 23], [0, 13, 11, 68, 7, 37, 21, 17], [0, 0, 0, 24, 0, 13, 7, 8], [0, 7, 6, 51, 4, 28, 16, 14], [0, 0, 0, 20, 0, 11, 6, 7], [0, 0, 0, 13, 0, 7, 4, 5], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  rw [pow_succ, P5, Az_eq]; decide
lemma P7 : Az ^ 7 = lit [[1, 95, 80, 390, 52, 214, 122, 90], [0, 44, 37, 219, 24, 120, 68, 54], [0, 24, 20, 144, 13, 79, 44, 38], [0, 0, 0, 44, 0, 24, 13, 15], [0, 13, 11, 105, 7, 57, 32, 30], [0, 0, 0, 37, 0, 20, 11, 13], [0, 0, 0, 24, 0, 13, 7, 9], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  rw [pow_succ, P6, Az_eq]; decide

/-- The coefficients of `(x - 1) (x^3 - x^2 - x - 1)^2`. -/
def c (i : ℕ) : ℤ := [-1, -1, -1, 3, 1, 1, -3, 1].getD i 0

def Q : Matrix St St ℤ := ∑ i ∈ Finset.range 8, c i • Az ^ i

lemma Q_eq : Q = lit [[0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]] := by
  simp only [Q, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    P2, P3, P4, P5, P6, P7, Az_eq]
  decide

lemma AQ : Az * lit [[0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]] = lit [[0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]] := by rw [Az_eq]; decide

lemma trBQ : Matrix.trace (Bz * lit [[0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]) = 0 := by rw [Bz_eq]; decide

/-- `u k = trace (B A^k)`. -/
def u (k : ℕ) : ℤ := Matrix.trace (Bz * Az ^ k)

lemma rec_sum (k : ℕ) : ∑ i ∈ Finset.range 8, c i * u (k + i) = 0 := by
  have h1 : ∀ k, Matrix.trace (Bz * Az ^ k * lit [[0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]) = 0 := by
    intro k
    induction k with
    | zero => simpa using trBQ
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc (Bz * Az ^ k), AQ]
      exact ih
  rw [← h1 k, ← Q_eq, Q, Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, u, pow_add, Matrix.mul_assoc]

lemma rec (k : ℕ) : -u k - u (k + 1) - u (k + 2) + 3 * u (k + 3) + u (k + 4) + u (k + 5)
    - 3 * u (k + 6) + u (k + 7) = 0 := by
  have := rec_sum k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c] at this
  norm_num at this
  linarith

lemma u0 : u 0 = 1 := by rw [u, pow_zero, Matrix.mul_one, Bz_eq]; decide
lemma u1 : u 1 = 4 := by rw [u, pow_one, Bz_eq, Az_eq]; decide
lemma u2 : u 2 = 11 := by rw [u, P2, Bz_eq]; decide
lemma u3 : u 3 = 24 := by rw [u, P3, Bz_eq]; decide
lemma u4 : u 4 = 53 := by rw [u, P4, Bz_eq]; decide
lemma u5 : u 5 = 112 := by rw [u, P5, Bz_eq]; decide
lemma u6 : u 6 = 231 := by rw [u, P6, Bz_eq]; decide

lemma trace_cast (k : ℕ) : ((Matrix.trace (B * A ^ k) : ℕ) : ℤ) = u k := by
  have hm : (B * A ^ k).map (Nat.cast : ℕ → ℤ) = Bz * Az ^ k := by
    have := map_mul (Nat.castRingHom ℤ).mapMatrix B (A ^ k)
    rw [map_pow] at this
    simpa [RingHom.mapMatrix_apply, Bz, Az] using this
  rw [u, ← hm]
  simp [Matrix.trace, Matrix.diag]

lemma a_int (n : ℕ) (hn : 3 ≤ n) : (a (n + 1) : ℤ) = (n + 1) * u n := by
  rw [a_formula hn]
  push_cast
  rw [trace_cast]

end Rec

section Final
open PowerSeries

lemma u7 : u 7 = 472 := by have := rec 0; norm_num [u0, u1, u2, u3, u4, u5, u6] at this ⊢; linarith
lemma u8 : u 8 = 953 := by have := rec 1; norm_num [u1, u2, u3, u4, u5, u6, u7] at this ⊢; linarith
lemma u9 : u 9 = 1908 := by have := rec 2; norm_num [u2, u3, u4, u5, u6, u7, u8] at this ⊢; linarith
lemma u10 : u 10 = 3795 := by have := rec 3; norm_num [u3, u4, u5, u6, u7, u8, u9] at this ⊢; linarith
lemma u11 : u 11 = 7504 := by have := rec 4; norm_num [u4, u5, u6, u7, u8, u9, u10] at this ⊢; linarith
lemma u12 : u 12 = 14765 := by have := rec 5; norm_num [u5, u6, u7, u8, u9, u10, u11] at this ⊢; linarith
lemma u13 : u 13 = 28928 := by have := rec 6; norm_num [u6, u7, u8, u9, u10, u11, u12] at this ⊢; linarith
def d : ℕ → ℤ
  | 0 => 1
  | 1 => -5
  | 2 => 7
  | 3 => -1
  | 4 => 2
  | 5 => -10
  | 6 => 2
  | 7 => 2
  | 8 => 5
  | 9 => -1
  | 10 => -1
  | 11 => -1
  | _ => 0

def r : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 33
  | 4 => -69
  | 5 => 16
  | 6 => -14
  | 7 => 82
  | 8 => -8
  | 9 => -20
  | 10 => -38
  | 11 => 9
  | 12 => 9
  | 13 => 8
  | _ => 0

def e : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => -15
  | _ => 0

def g (k : ℕ) : ℤ := (a k : ℤ) - e k

lemma g_succ (n : ℕ) (hn : 3 ≤ n) : g (n + 1) = (n + 1) * u n := by
  rw [g, a_int n hn]
  have : e (n + 1) = 0 := by
    rcases n with _ | _ | _ | n
    all_goals first | omega | rfl
  rw [this, sub_zero]

lemma g0 : g 0 = 0 := by simp [g, e, a_one, a_two, a_three, a]
lemma g1 : g 1 = 0 := by simp [g, e, a_one, a_two, a_three]
lemma g2 : g 2 = 0 := by simp [g, e, a_one, a_two, a_three]
lemma g3 : g 3 = 33 := by simp [g, e, a_one, a_two, a_three]
lemma g4 : g 4 = 96 := by rw [g_succ 3 (by norm_num), u3]; norm_num
lemma g5 : g 5 = 265 := by rw [g_succ 4 (by norm_num), u4]; norm_num
lemma g6 : g 6 = 672 := by rw [g_succ 5 (by norm_num), u5]; norm_num
lemma g7 : g 7 = 1617 := by rw [g_succ 6 (by norm_num), u6]; norm_num
lemma g8 : g 8 = 3776 := by rw [g_succ 7 (by norm_num), u7]; norm_num
lemma g9 : g 9 = 8577 := by rw [g_succ 8 (by norm_num), u8]; norm_num
lemma g10 : g 10 = 19080 := by rw [g_succ 9 (by norm_num), u9]; norm_num
lemma g11 : g 11 = 41745 := by rw [g_succ 10 (by norm_num), u10]; norm_num
lemma g12 : g 12 = 90048 := by rw [g_succ 11 (by norm_num), u11]; norm_num
lemma g13 : g 13 = 191945 := by rw [g_succ 12 (by norm_num), u12]; norm_num
lemma g14 : g 14 = 404992 := by rw [g_succ 13 (by norm_num), u13]; norm_num

lemma poly_eq (f : ℕ → ℤ) (N : ℕ) (P : PowerSeries ℤ) (h : P = ∑ j ∈ Finset.range N, C (f j) * X ^ j) (k : ℕ) :
    coeff k P = if k < N then f k else 0 := by
  rw [h, map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma coeff_term (k j : ℕ) (x : ℤ) :
    coeff k (PowerSeries.mk g * (C x * X ^ j)) = if j ≤ k then x * g (k - j) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

lemma D_eq : ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3 : PowerSeries ℤ) =
    ∑ j ∈ Finset.range 12, C (d j) * X ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, d, map_neg, map_one, map_ofNat]
  ring

lemma R_eq : (X ^ 3 * (33 - 69 * X + 16 * X ^ 2 - 14 * X ^ 3 + 82 * X ^ 4 - 8 * X ^ 5 -
        20 * X ^ 6 - 38 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10) : PowerSeries ℤ) =
    ∑ j ∈ Finset.range 14, C (r j) * X ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, r, map_neg, map_one, map_zero, map_ofNat]
  ring

lemma E_eq : (X + 4 * X ^ 2 - 15 * X ^ 3 : PowerSeries ℤ) =
    ∑ j ∈ Finset.range 4, C (e j) * X ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e, map_neg, map_one, map_zero, map_ofNat]
  ring

lemma mk_sub : PowerSeries.mk (fun n : ℕ => (a n : ℤ)) - (X + 4 * X ^ 2 - 15 * X ^ 3) = PowerSeries.mk g := by
  ext k
  rw [map_sub, poly_eq e 4 _ E_eq, coeff_mk, coeff_mk, g]
  rcases k with _ | _ | _ | _ | k <;> simp [e]


lemma key (k : ℕ) :
    ∑ j ∈ Finset.range 12, (if j ≤ k then d j * g (k - j) else 0) = if k < 14 then r k else 0 := by
  rcases Nat.lt_or_ge k 15 with hk | hk
  · interval_cases k <;> simp [Finset.sum_range_succ, d, r, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 15 := ⟨k - 15, by omega⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_pos (show 0 ≤ m + 15 by omega), if_pos (show 1 ≤ m + 15 by omega), if_pos (show 2 ≤ m + 15 by omega), if_pos (show 3 ≤ m + 15 by omega), if_pos (show 4 ≤ m + 15 by omega), if_pos (show 5 ≤ m + 15 by omega), if_pos (show 6 ≤ m + 15 by omega), if_pos (show 7 ≤ m + 15 by omega), if_pos (show 8 ≤ m + 15 by omega), if_pos (show 9 ≤ m + 15 by omega), if_pos (show 10 ≤ m + 15 by omega), if_pos (show 11 ≤ m + 15 by omega), Nat.sub_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega]
    rw [if_neg (by omega)]
    have h0 := g_succ (m + 14) (by omega)
    have h1 := g_succ (m + 13) (by omega)
    have h2 := g_succ (m + 12) (by omega)
    have h3 := g_succ (m + 11) (by omega)
    have h4 := g_succ (m + 10) (by omega)
    have h5 := g_succ (m + 9) (by omega)
    have h6 := g_succ (m + 8) (by omega)
    have h7 := g_succ (m + 7) (by omega)
    have h8 := g_succ (m + 6) (by omega)
    have h9 := g_succ (m + 5) (by omega)
    have h10 := g_succ (m + 4) (by omega)
    have h11 := g_succ (m + 3) (by omega)
    have r0 : -u (m+3) - u (m+4) - u (m+5) + 3 * u (m+6) + u (m+7) + u (m+8) - 3 * u (m+9) + u (m+10) = 0 := rec (m + 3)
    have r1 : -u (m+4) - u (m+5) - u (m+6) + 3 * u (m+7) + u (m+8) + u (m+9) - 3 * u (m+10) + u (m+11) = 0 := rec (m + 4)
    have r2 : -u (m+5) - u (m+6) - u (m+7) + 3 * u (m+8) + u (m+9) + u (m+10) - 3 * u (m+11) + u (m+12) = 0 := rec (m + 5)
    have r3 : -u (m+6) - u (m+7) - u (m+8) + 3 * u (m+9) + u (m+10) + u (m+11) - 3 * u (m+12) + u (m+13) = 0 := rec (m + 6)
    have r4 : -u (m+7) - u (m+8) - u (m+9) + 3 * u (m+10) + u (m+11) + u (m+12) - 3 * u (m+13) + u (m+14) = 0 := rec (m + 7)
    simp only [d]
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    linear_combination (4 + 1 * (m : ℤ)) * r0 + (1 + 0 * (m : ℤ)) * r1 + (1 + 0 * (m : ℤ)) * r2 + (-25 + -2 * (m : ℤ)) * r3 + (15 + 1 * (m : ℤ)) * r4

theorem main_proof : type_of% @OMA.S_oeis_a005777.main := by
  rw [mk_sub, D_eq, R_eq]
  ext k
  rw [poly_eq r 14 _ rfl, Finset.mul_sum, map_sum]
  simp only [coeff_term]
  rw [← key k]

end Final


end A005777Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a005777.main := A005777Proof.main_proof
