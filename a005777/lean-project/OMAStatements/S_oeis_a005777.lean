import Mathlib

/-!
# A005777: Rook polynomials.

Source: https://oeis.org/A005777
Credit: @agi2029

Conjecture: G.f.: x + 4*x^2 - 15*x^3 + x^3*((33 - 69*x + 16*x^2 - 14*x^3 + 82*x^4 - 8*x^5 - 20*x^6 - 38*x^7 + 9*x^8 + 9*x^9 + 8*x^10) / ((1 - x)^2 * (1 - x - x^2 - x^3)^3)).
(Vaclav Kotesovec, Aug 27 2016)

Conventions:
- OEIS offset is 1: for n >= 1, a n is the rook number sigma_{n, n - 1} of the n x n
  cyclic 4-diagonal board B_n = {(i, j) in Fin n x Fin n | (j - i) mod n in {0, 1, 2, 3}},
  from E. G. Whitehead Jr., Four-discordant permutations, J. Austral. Math. Soc. Ser. A
  28 (1979), 369-377, Table 1 (OEIS A259985, subdiagonal k = n - 1). For n < 4 the
  board is the full n x n board, as in that table.
- We set a 0 = 0 so that PowerSeries.mk (fun n => (a n : ℤ)) equals sum_{n >= 1} a(n) X^n,
  matching the generating function starting at x + 4*x^2 + 18*x^3 + ...
- Since (1 - X)^2 * (1 - X - X^2 - X^3)^3 has constant term 1 (hence is a unit in
  PowerSeries ℤ), the rational generating function identity is stated equivalently with
  the denominator cleared in PowerSeries ℤ.
- Checked in Python: the definition (brute force for n <= 7, and an independent
  row-by-row count) reproduces the OEIS data a(1..29) = 1, 4, 18, 96, 265, 672, 1617, ...,
  and these values satisfy the identity below through degree 30.
-/

namespace OMA.S_oeis_a005777

/-- The n x n cyclic 4-diagonal board of 4-discordant permutations:
cells (i, j) with (j - i) mod n in {0, 1, 2, 3}. -/
def board (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => (p.2.val + n - p.1.val) % n < 4

/-- A set of cells is a non-attacking rook placement if no two distinct cells share a row
or a column. -/
def IsRookPlacement {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
  (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q)

instance {n : ℕ} (S : Finset (Fin n × Fin n)) : Decidable (IsRookPlacement S) :=
  instDecidableAnd

/-- a n (for n >= 1) is the number of placements of n - 1 non-attacking rooks on the
n x n cyclic 4-diagonal board B_n (Whitehead 1979, Table 1, subdiagonal k = n - 1),
with a 0 = 0 so the ordinary generating function starts at x. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => (((board (n + 1)).powersetCard n).filter IsRookPlacement).card

open PowerSeries in
/-- Kotesovec's 2016 conjectured generating function for A005777, cleared of its unit
denominator (1 - X)^2 * (1 - X - X^2 - X^3)^3 in PowerSeries ℤ. -/
theorem main :
    (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) -
        (X + 4 * X ^ 2 - 15 * X ^ 3)) *
      ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3) =
      X ^ 3 * (33 - 69 * X + 16 * X ^ 2 - 14 * X ^ 3 + 82 * X ^ 4 - 8 * X ^ 5 -
        20 * X ^ 6 - 38 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10) := by
  sorry

end OMA.S_oeis_a005777
