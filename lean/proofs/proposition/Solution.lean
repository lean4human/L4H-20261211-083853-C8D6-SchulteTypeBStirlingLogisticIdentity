-- trureturing-ref: 5708a92ef70c509f0767a29ea6b8a1dadafee0a3
import Target
import D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic

open Polynomial
open D5.S3.Combinatorics.BinomialBases
open D5.S3.Combinatorics.BinomialBases.MonicAnnihilatorStirlingTransform (T S connectionRow)

private theorem schulte_upstream_stirling (n k : ℕ) :
    T 1 2 n k = (schulteTypeBStirling n k : ℂ) := by
  induction n generalizing k with
  | zero =>
      cases k <;> simp [T, S, connectionRow, coeff_one, schulteTypeBStirling]
  | succ n ih =>
      cases k with
      | zero =>
          calc
            _ = T 1 2 n 0 := by
              simp [T, S, connectionRow, add_mul, mul_coeff_zero]
            _ = _ := ih 0
      | succ k =>
          calc
            _ = T 1 2 n k + (2 * ((k : ℂ) + 1) + 1) * T 1 2 n (k + 1) := by
              simp only [T, S, connectionRow, add_mul, coeff_add, coeff_X_mul,
                coeff_C_mul, coeff_derivative, zero_mul, sub_zero, Nat.cast_succ, Nat.cast_add] <;> ring
            _ = _ := by
              norm_num [ih, schulteTypeBStirling, Nat.cast_add, Nat.cast_mul]

private theorem schulte_weighted_sum_eq (n : ℕ) :
    schulteWeightedSum n = SchulteTypeBStirlingLogistic.weightedSum n := by
  unfold schulteWeightedSum SchulteTypeBStirlingLogistic.weightedSum
  apply Finset.sum_congr rfl
  intro k _
  rw [schulte_upstream_stirling n k]

theorem wishpool_solution : wishpool_target_prop := by
  have h := SchulteTypeBStirlingLogistic.result
  unfold SchulteTypeBStirlingLogistic.claim at h
  obtain ⟨hUnique, hCoefficients⟩ := h
  unfold wishpool_target_prop
  constructor
  · simpa only [schulteIsLogisticSeries, SchulteTypeBStirlingLogistic.IsSourceSeries] using hUnique
  · intro L hL n
    change SchulteTypeBStirlingLogistic.IsSourceSeries L at hL
    obtain ⟨hSum, hNormalization⟩ := hCoefficients L hL n
    refine ⟨(schulte_weighted_sum_eq n).trans hSum, ?_⟩
    unfold SchulteTypeBStirlingLogistic.sourceDenominator at hNormalization
    exact hNormalization
