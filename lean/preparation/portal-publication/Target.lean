import Mathlib

open scoped BigOperators

def schulteTypeBStirling : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, k + 1 => 0
  | n + 1, 0 => schulteTypeBStirling n 0
  | n + 1, k + 1 =>
      schulteTypeBStirling n k + (2 * (k + 1) + 1) * schulteTypeBStirling n (k + 1)

def schulteIsLogisticSeries (L : PowerSeries ℚ) : Prop :=
  (1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) * L = 1

noncomputable def schulteWeightedSum (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (((match k with | 0 => 1 | j + 1 => Nat.doubleFactorial (2 * j + 1)) : ℕ) : ℂ) *
      (schulteTypeBStirling n k : ℂ) * (-1 : ℂ) ^ k / (k + 1 : ℂ)

def wishpool_target_prop : Prop :=
  (∃! L : PowerSeries ℚ, schulteIsLogisticSeries L) ∧
  ∀ L : PowerSeries ℚ, schulteIsLogisticSeries L →
    ∀ n : ℕ,
      let r : ℚ := (Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L)
      let a : ℤ := ((Nat.factorial n : ℚ) * PowerSeries.coeff n L).num
      let q : ℕ := 2 ^ padicValNat 2 (n + 1)
      schulteWeightedSum n = (r : ℂ) ∧
      r = (a : ℚ) / (q : ℚ) ∧
      r.num = a ∧ r.den = q
