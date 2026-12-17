import Mathlib

namespace OMA.S_oeis_a121065

def unitEs (n : ℕ) : ℕ :=
  ([1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 2, 4, 3, 3] : List ℕ)[n]?.getD 0

def tensEs (n : ℕ) : ℕ :=
  ([0, 0, 1, 0, 0, 0, 0, 2, 1, 1] : List ℕ)[n]?.getD 0

def belowHundredEs (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n < 20 then unitEs n else
    tensEs (n / 10) + (if n % 10 = 0 then 0 else unitEs (n % 10))

def blockEs (n : ℕ) : ℕ :=
  (if n < 100 then 0 else unitEs (n / 100) + 1) + belowHundredEs (n % 100)

/-- The e counts of the short-scale suffixes from units through sextillion.
The parameter for higher suffixes allows for naming conventions beyond these. -/
def lowEs (n : ℕ) : ℕ :=
  (List.range 8).foldl (fun s i =>
    let d := n / 1000^i % 1000
    s + blockEs d + if i = 7 ∧ d ≠ 0 then 1 else 0) 0

def higherEs (suffix : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    let d := n % 1000
    blockEs d + (if d = 0 then 0 else suffix i) +
      higherEs suffix (i + 1) fuel (n / 1000)

def letterCount (suffix : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n < 1000^8 then lowEs n else
    lowEs n + higherEs suffix 8 (Nat.log 1000 n + 1) (n / 1000^8)

noncomputable def leastWord (suffix : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m | letterCount suffix m = n}

theorem main :
    ∀ suffix : ℕ → ℕ,
      (∀ n : ℕ, 9 < n →
        (leastWord suffix n : ℤ) = leastWord suffix (n - 1) +
          1000 * leastWord suffix (n - 7) - 1000 * leastWord suffix (n - 8)) ∧
      (PowerSeries.mk (fun n => (leastWord suffix n : ℤ)) *
        ((PowerSeries.X - 1) * (1000 * PowerSeries.X^7 - 1)) =
        PowerSeries.mk (fun n =>
          ([2, -2, 3, 8, 6, 94, 6, -1800, 3000, -1000] : List ℤ)[n]?.getD 0)) := by
  sorry

end OMA.S_oeis_a121065
