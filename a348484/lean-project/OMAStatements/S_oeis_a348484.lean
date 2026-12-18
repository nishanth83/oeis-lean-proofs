import Mathlib

/-!
# A348484: Maximum number of squares on an n X n chessboard such that no two are two steps apart
horizontally or vertically.

Source: https://oeis.org/A348484 (Yang Hong, Oct 20 2021)
Credit: @nishanth83 (Nishanth Ulhas Nair)

Conjectures (OEIS):
- a(n) = n^2/2 for n == 0 (mod 4);
- a(n) = (n^2 + 1)/2 for n == 1 or 3 (mod 4);
- a(n) = n^2/2 + 2 for n == 2 (mod 4).

Conventions: squares are pairs `(x, y)` of natural numbers with `x, y < n`. Two squares are two
steps apart horizontally or vertically when they share a coordinate and their other coordinates
differ by exactly 2. A set of squares is admissible when no two of its squares are two steps apart,
and `a n` is the largest size of an admissible set (the set of sizes is bounded by `n ^ 2`).
Checked by exact integer programming for 1 ≤ n ≤ 20; this reproduces the OEIS data
1, 4, 5, 8, 13, 20, 25, 32, 41, 52.
-/

namespace OMA.S_oeis_a348484

/-- The squares `p` and `q` are two steps apart horizontally or vertically. -/
def TwoApart (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 2 = q.2 ∨ q.2 + 2 = p.2)) ∨
    (p.2 = q.2 ∧ (p.1 + 2 = q.1 ∨ q.1 + 2 = p.1))

/-- `S` is a set of squares of the `n × n` board, no two of them two steps apart. -/
def Admissible (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ Finset.range n ×ˢ Finset.range n ∧ ∀ p ∈ S, ∀ q ∈ S, ¬ TwoApart p q

/-- A348484(n): the maximum size of an admissible set of squares. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ S, Admissible n S ∧ S.card = k}

/-- Yang Hong's conjectured formulas for A348484. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (n % 4 = 0 → a n = n ^ 2 / 2) ∧
    (n % 2 = 1 → a n = (n ^ 2 + 1) / 2) ∧
    (n % 4 = 2 → a n = n ^ 2 / 2 + 2) := by
  sorry

end OMA.S_oeis_a348484
