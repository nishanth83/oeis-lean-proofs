import OMAStatements.S_oeis_a348484

-- Problem: A348484: maximum number of squares on an n X n chessboard such that no two are two steps
-- apart horizontally or vertically.
-- Credit: @nishanth83 (Nishanth Ulhas Nair)
-- Proof of Yang Hong's conjectured formulas. The extremal set is the checkerboard of 2 x 2 blocks
-- S0 = {(x, y) : x / 2 + y / 2 even}. For the upper bound, each square outside S0 is matched to a
-- square of S0 two steps away (along its row, or along its column in the last unpaired column),
-- injectively; an admissible set meets each matched pair at most once, so it has at most |S0|
-- squares. Finally |S0| = A^2 + B^2 with A, B the numbers of x < n with x / 2 even, odd.

namespace OMA.P_oeis_a348484

open OMA.S_oeis_a348484

/-- Partner coordinate: `y + 2` or `y - 2`, flipping the parity of `y / 2`. -/
def hp (y : ℕ) : ℕ := if y / 2 % 2 = 0 then y + 2 else y - 2

/-- The squares of the `n × n` board. -/
def board (n : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n

/-- The checkerboard of `2 × 2` blocks. -/
def S0 (n : ℕ) : Finset (ℕ × ℕ) := (board n).filter fun c => (c.1 / 2 + c.2 / 2) % 2 = 0

/-- The matching map into `S0`. -/
def φ (n : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if (c.1 / 2 + c.2 / 2) % 2 = 0 then c
  else if c.2 / 2 % 2 = 0 ∧ n ≤ c.2 + 2 then (hp c.1, c.2) else (c.1, hp c.2)

lemma mem_board {n : ℕ} {c : ℕ × ℕ} : c ∈ board n ↔ c.1 < n ∧ c.2 < n := by
  simp [board, Finset.mem_product]

lemma φ_mem {n : ℕ} {c : ℕ × ℕ} (hc : c ∈ board n) : φ n c ∈ S0 n := by
  obtain ⟨x, y⟩ := c
  rw [mem_board] at hc
  simp only at hc
  simp only [φ, S0, Finset.mem_filter, mem_board, hp]
  split_ifs <;> simp only [] <;> omega

lemma φ_fiber {n : ℕ} {c d : ℕ × ℕ} (hc : c ∈ board n) (hd : d ∈ board n)
    (h : φ n c = φ n d) : c = d ∨ TwoApart c d := by
  obtain ⟨x, y⟩ := c
  obtain ⟨u, v⟩ := d
  rw [mem_board] at hc hd
  simp only at hc hd
  simp only [φ, hp] at h
  simp only [TwoApart, Prod.mk.injEq]
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma S0_adm (n : ℕ) : Admissible n (S0 n) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  rintro ⟨x, y⟩ hp' ⟨u, v⟩ hq
  simp only [S0, Finset.mem_filter, mem_board] at hp' hq
  simp only [TwoApart]
  omega

lemma card_le {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : Admissible n S) : S.card ≤ (S0 n).card := by
  refine Finset.card_le_card_of_injOn (φ n) (fun c hc => φ_mem (hS.1 hc)) ?_
  intro c hc d hd h
  rcases φ_fiber (hS.1 hc) (hS.1 hd) h with h' | h'
  · exact h'
  · exact absurd h' (hS.2 c hc d hd)

/-- Coordinates `x < n` with `x / 2` even. -/
def A (n : ℕ) : Finset ℕ := (Finset.range n).filter fun x => x / 2 % 2 = 0

/-- Coordinates `x < n` with `x / 2` odd. -/
def B (n : ℕ) : Finset ℕ := (Finset.range n).filter fun x => x / 2 % 2 = 1

lemma S0_eq (n : ℕ) : S0 n = A n ×ˢ A n ∪ B n ×ˢ B n := by
  ext ⟨x, y⟩
  simp only [S0, A, B, Finset.mem_filter, mem_board, Finset.mem_union, Finset.mem_product,
    Finset.mem_range]
  omega

lemma card_S0 (n : ℕ) : (S0 n).card = (A n).card ^ 2 + (B n).card ^ 2 := by
  rw [S0_eq, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
  · ring
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  simp only [A, B, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h1 h2
  omega

lemma card_A (n : ℕ) : (A n).card = 2 * (n / 4) + min (n % 4) 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [A, Finset.range_add_one, Finset.filter_insert] at ih ⊢
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

lemma card_B (n : ℕ) : (B n).card = 2 * (n / 4) + (n % 4 - min (n % 4) 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [B, Finset.range_add_one, Finset.filter_insert] at ih ⊢
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

lemma a_eq (n : ℕ) : a n = (A n).card ^ 2 + (B n).card ^ 2 := by
  rw [← card_S0]
  unfold a
  apply IsGreatest.csSup_eq
  refine ⟨⟨S0 n, S0_adm n, rfl⟩, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact card_le hS

lemma formulas (k : ℕ) :
    (2 * k) ^ 2 + (2 * k) ^ 2 = (4 * k) ^ 2 / 2 ∧
    (2 * k + 1) ^ 2 + (2 * k) ^ 2 = ((4 * k + 1) ^ 2 + 1) / 2 ∧
    (2 * k + 2) ^ 2 + (2 * k) ^ 2 = (4 * k + 2) ^ 2 / 2 + 2 ∧
    (2 * k + 2) ^ 2 + (2 * k + 1) ^ 2 = ((4 * k + 3) ^ 2 + 1) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)).symm
  · exact (Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)).symm
  · rw [Nat.div_eq_of_eq_mul_left (by norm_num) (show (4 * k + 2) ^ 2 = (8 * k ^ 2 + 8 * k + 2) * 2
      by ring)]
    ring
  · exact (Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)).symm

theorem main' : ∀ n : ℕ, 1 ≤ n →
    (n % 4 = 0 → a n = n ^ 2 / 2) ∧
    (n % 2 = 1 → a n = (n ^ 2 + 1) / 2) ∧
    (n % 4 = 2 → a n = n ^ 2 / 2 + 2) := by
  intro n _
  rw [a_eq, card_A, card_B]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hk : (4 * k + r) / 4 = k := by omega
  have hm : (4 * k + r) % 4 = r := by omega
  rw [hk, hm]
  obtain ⟨f0, f1, f2, f3⟩ := formulas k
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | omega | (norm_num at f0 f1 f2 f3 ⊢; first | exact f0 | exact f1 | exact f2 | exact f3)

end OMA.P_oeis_a348484

theorem OMA.solution : type_of% @OMA.S_oeis_a348484.main := OMA.P_oeis_a348484.main'
