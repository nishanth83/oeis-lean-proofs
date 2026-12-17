import OMAStatements.S_oeis_a121065

-- Problem: A121065: smallest number in English which contains n letter 'E's.
-- Credit: @nishanth83 (Nishanth Ulhas Nair)
-- Disproof. The conjectured recurrence a(n) = a(n-1) + 1000 a(n-7) - 1000 a(n-8) fails at n = 50,
-- because the word sextillion contains an e. Every value involved is below 1000^8, so the
-- suffix parameter plays no role:
--   a(42) = 317317317317317317, a(43) = 1317317317317317317,
--   a(49) = 317317317317317317317, a(50) = 1117317317317317317317,
-- while the recurrence predicts a(50) = 1317317317317317317317.
-- Each block of three digits has at most 7 e's, 317 is the least block with 7, and every block
-- below 117 has at most 5; counting blocks pins down the four least values.

namespace A121065Disproof

open OMA.S_oeis_a121065

/-- e's in the `k` lowest blocks of three digits of `n`. -/
def S : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => blockEs (n % 1000) + S k (n / 1000)

/-- `R k` is 317 written `k` times. -/
def R : ℕ → ℕ
  | 0 => 0
  | k + 1 => 317 + 1000 * R k

set_option maxRecDepth 100000 in
lemma blk_le : ∀ d < 1000, blockEs d ≤ 7 := by decide

set_option maxRecDepth 100000 in
lemma blk_seven : ∀ d < 1000, blockEs d = 7 → 317 ≤ d := by decide

set_option maxRecDepth 100000 in
lemma blk_small : ∀ d < 117, blockEs d ≤ 5 := by decide

lemma blk_zero : blockEs 0 = 0 := by decide

lemma blk_one : blockEs 1 = 1 := by decide

lemma blk_117 : blockEs 117 = 6 := by decide

lemma blk_mod (n : ℕ) : blockEs (n % 1000) ≤ 7 :=
  blk_le _ (Nat.mod_lt _ (by norm_num))

lemma S_le (k n : ℕ) : S k n ≤ 7 * k := by
  induction k generalizing n with
  | zero => simp [S]
  | succ k ih =>
    simp only [S]
    have h1 := blk_mod n
    have h2 := ih (n / 1000)
    omega

lemma S_max (k n : ℕ) (h : S k n = 7 * k) : R k ≤ n := by
  induction k generalizing n with
  | zero => simp [R]
  | succ k ih =>
    simp only [S] at h
    have h1 := blk_mod n
    have h2 := S_le k (n / 1000)
    have h3 : blockEs (n % 1000) = 7 := by omega
    have h4 : S k (n / 1000) = 7 * k := by omega
    have h5 := blk_seven _ (Nat.mod_lt _ (by norm_num)) h3
    have h6 := ih _ h4
    have h7 := Nat.mod_add_div n 1000
    simp only [R]
    omega

/-- Splitting off the top block. -/
lemma S_top (k t r : ℕ) (hr : r < 1000 ^ k) :
    S (k + 1) (t * 1000 ^ k + r) = S k r + blockEs (t % 1000) := by
  induction k generalizing r with
  | zero =>
    simp at hr
    subst hr
    simp [S]
  | succ k ih =>
    have e : t * 1000 ^ (k + 1) + r = r + 1000 * (t * 1000 ^ k) := by ring
    have hr' : r / 1000 < 1000 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hr
    rw [e]
    show blockEs ((r + 1000 * (t * 1000 ^ k)) % 1000) +
        S (k + 1) ((r + 1000 * (t * 1000 ^ k)) / 1000) = S (k + 1) r + blockEs (t % 1000)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by norm_num),
      add_comm (r / 1000), ih _ hr']
    simp only [S]
    omega

lemma S_succ_of_lt (k r : ℕ) (hr : r < 1000 ^ k) : S (k + 1) r = S k r := by
  have := S_top k 0 r hr
  simpa [blk_zero] using this

lemma S_mono_of_lt (k j r : ℕ) (hr : r < 1000 ^ k) : S (k + j) r = S k r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hr' : r < 1000 ^ (k + j) :=
      lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← add_assoc, S_succ_of_lt _ _ hr', ih]

lemma lowEs_eq (n : ℕ) :
    lowEs n = S 8 n + (if n / 1000 ^ 7 % 1000 ≠ 0 then 1 else 0) := by
  simp only [lowEs, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, S, Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- The e-count of a nonzero number below `1000 ^ 7`. -/
lemma count_lt7 (s : ℕ → ℕ) (m : ℕ) (h0 : m ≠ 0) (h : m < 1000 ^ 7) :
    letterCount s m = S 7 m := by
  have h8 : m < 1000 ^ 8 := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hz : m / 1000 ^ 7 = 0 := Nat.div_eq_of_lt h
  simp only [letterCount, h0, h8, if_false, if_true, lowEs_eq, hz, Nat.zero_mod, ne_eq,
    not_true_eq_false, add_zero]
  exact S_succ_of_lt 7 m h

/-- The e-count of a number in `[1000 ^ 7, 2 * 1000 ^ 7)`. -/
lemma count_sext (s : ℕ → ℕ) (r : ℕ) (h : r < 1000 ^ 7) :
    letterCount s (1000 ^ 7 + r) = S 7 r + 2 := by
  have h8 : 1000 ^ 7 + r < 1000 ^ 8 := by
    have : (1000 : ℕ) ^ 8 = 1000 * 1000 ^ 7 := by norm_num
    omega
  have h0 : 1000 ^ 7 + r ≠ 0 := by positivity
  have hq : (1000 ^ 7 + r) / 1000 ^ 7 = 1 := by
    rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (by positivity), Nat.div_eq_of_lt h]
  have hs := S_top 7 1 r h
  rw [one_mul, show (1 : ℕ) % 1000 = 1 by norm_num, blk_one] at hs
  simp only [letterCount, h0, h8, if_false, if_true, lowEs_eq, hq, hs]
  norm_num

lemma least_eq (s : ℕ → ℕ) (n v : ℕ) (hv : letterCount s v = n)
    (hlt : ∀ m < v, letterCount s m ≠ n) : leastWord s n = v := by
  unfold leastWord
  have hv' : v ∈ {m | letterCount s m = n} := hv
  apply le_antisymm (Nat.sInf_le hv')
  apply le_csInf ⟨v, hv'⟩
  intro m hm
  by_contra hc
  exact hlt m (by omega) hm

lemma R6 : R 6 = 317317317317317317 := by decide
lemma R7 : R 7 = 317317317317317317317 := by decide

lemma count_zero (s : ℕ → ℕ) : letterCount s 0 = 1 := by simp [letterCount]

lemma a42 (s : ℕ → ℕ) : leastWord s 42 = 317317317317317317 := by
  apply least_eq
  · rw [count_lt7 s _ (by norm_num) (by norm_num), ← R6]
    show S 7 (R 6) = 42
    rw [S_succ_of_lt 6 _ (by rw [R6]; norm_num)]
    decide
  · intro m hm hc
    by_cases h0 : m = 0
    · subst h0; rw [count_zero] at hc; omega
    have h6 : m < 1000 ^ 6 := by omega
    rw [count_lt7 s m h0 (by omega), S_succ_of_lt 6 m h6] at hc
    have := S_max 6 m (by omega)
    rw [R6] at this
    omega

lemma a49 (s : ℕ → ℕ) : leastWord s 49 = 317317317317317317317 := by
  apply least_eq
  · rw [count_lt7 s _ (by norm_num) (by norm_num), ← R7]
    decide
  · intro m hm hc
    by_cases h0 : m = 0
    · subst h0; rw [count_zero] at hc; omega
    rw [count_lt7 s m h0 (by omega)] at hc
    have := S_max 7 m (by omega)
    rw [R7] at this
    omega

lemma a43 (s : ℕ → ℕ) : leastWord s 43 = 1317317317317317317 := by
  apply least_eq
  · rw [count_lt7 s _ (by norm_num) (by norm_num)]
    have := S_top 6 1 (R 6) (by rw [R6]; norm_num)
    rw [R6, one_mul] at this
    norm_num at this ⊢
    rw [this, ← R6, blk_one]
    decide
  · intro m hm hc
    by_cases h0 : m = 0
    · subst h0; rw [count_zero] at hc; omega
    rw [count_lt7 s m h0 (by omega)] at hc
    by_cases h6 : m < 1000 ^ 6
    · rw [S_succ_of_lt 6 m h6] at hc
      have := S_le 6 m
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, m = 1 * 1000 ^ 6 + r := ⟨m - 1000 ^ 6, by omega⟩
      have hr : r < 1000 ^ 6 := by omega
      rw [S_top 6 1 r hr, blk_one] at hc
      have := S_max 6 r (by omega)
      rw [R6] at this
      omega

lemma a50 (s : ℕ → ℕ) : leastWord s 50 = 1117317317317317317317 := by
  apply least_eq
  · have e : (1117317317317317317317 : ℕ) = 1000 ^ 7 + (117 * 1000 ^ 6 + R 6) := by
      rw [R6]; norm_num
    rw [e, count_sext s _ (by rw [R6]; norm_num), S_top 6 117 (R 6) (by rw [R6]; norm_num)]
    rw [show 117 % 1000 = 117 by norm_num, blk_117]
    decide
  · intro m hm hc
    by_cases h7 : m < 1000 ^ 7
    · by_cases h0 : m = 0
      · subst h0; rw [count_zero] at hc; omega
      rw [count_lt7 s m h0 h7] at hc
      have := S_le 7 m
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, m = 1000 ^ 7 + r := ⟨m - 1000 ^ 7, by omega⟩
      have hr : r < 1000 ^ 7 := by omega
      rw [count_sext s r hr] at hc
      have hd := Nat.div_add_mod r (1000 ^ 6)
      have hq : r % 1000 ^ 6 < 1000 ^ 6 := Nat.mod_lt _ (by positivity)
      have ht : r / 1000 ^ 6 ≤ 117 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
        omega
      have hsplit := S_top 6 (r / 1000 ^ 6) (r % 1000 ^ 6) hq
      rw [mul_comm, hd] at hsplit
      rw [hsplit, Nat.mod_eq_of_lt (by omega : r / 1000 ^ 6 < 1000)] at hc
      have hS := S_le 6 (r % 1000 ^ 6)
      rcases Nat.lt_or_ge (r / 1000 ^ 6) 117 with hlt | hge
      · have := blk_small _ hlt
        omega
      · have ht' : r / 1000 ^ 6 = 117 := by omega
        rw [ht', blk_117] at hc
        have := S_max 6 (r % 1000 ^ 6) (by omega)
        rw [R6] at this
        omega

theorem disproof : ¬ ∀ suffix : ℕ → ℕ,
      (∀ n : ℕ, 9 < n →
        (leastWord suffix n : ℤ) = leastWord suffix (n - 1) +
          1000 * leastWord suffix (n - 7) - 1000 * leastWord suffix (n - 8)) ∧
      (PowerSeries.mk (fun n => (leastWord suffix n : ℤ)) *
        ((PowerSeries.X - 1) * (1000 * PowerSeries.X ^ 7 - 1)) =
        PowerSeries.mk (fun n =>
          ([2, -2, 3, 8, 6, 94, 6, -1800, 3000, -1000] : List ℤ)[n]?.getD 0)) := by
  intro h
  have h50 := (h (fun _ => 0)).1 50 (by norm_num)
  norm_num [a50, a49, a43, a42] at h50

end A121065Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121065.main) := A121065Disproof.disproof
