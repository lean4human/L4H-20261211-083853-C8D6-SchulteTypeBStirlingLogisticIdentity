-- trureturing-ref: 72152639285555bc8a78c8eeb4d38e0121709e1b
import Target
import D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic

open Polynomial
open D5.S3.Combinatorics.BinomialBases
open D5.S3.Combinatorics.BinomialBases.MonicAnnihilatorStirlingTransform (T S connectionRow)

private theorem Schulte.stirling (n k : ℕ) :
    T 1 2 n k = (schulteTypeBStirling n k : ℂ) := by
  induction n generalizing k with
  | zero =>
      cases k <;> simp [T, S, connectionRow, coeff_one, schulteTypeBStirling]
  | succ n ih =>
      cases k with
      | zero =>
          simpa [T, S, connectionRow, add_mul, mul_coeff_zero, schulteTypeBStirling] using ih 0
      | succ k =>
          have step : T 1 2 (n + 1) (k + 1) =
              T 1 2 n k + (2 * ((k : ℂ) + 1) + 1) * T 1 2 n (k + 1) := by
            simp only [T, S, connectionRow, add_mul, coeff_add, coeff_X_mul,
              coeff_C_mul, coeff_derivative, zero_mul, sub_zero]
            ring
          rw [step, ih k, ih (k + 1), schulteTypeBStirling]
          push_cast
          ring

private theorem Schulte.weighted (n : ℕ) :
    schulteWeightedSum n = SchulteTypeBStirlingLogistic.weightedSum n := by
  unfold schulteWeightedSum SchulteTypeBStirlingLogistic.weightedSum
  apply Finset.sum_congr rfl
  intro k _
  rw [Schulte.stirling]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨unique, coefficients⟩ := SchulteTypeBStirlingLogistic.result
  refine ⟨unique, ?_⟩
  intro L hL n
  obtain ⟨weighted, normalization⟩ := coefficients L hL n
  exact ⟨(Schulte.weighted n).trans weighted, normalization⟩
