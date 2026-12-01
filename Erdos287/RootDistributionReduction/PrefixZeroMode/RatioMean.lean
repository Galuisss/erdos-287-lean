import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage

theorem norm_ratioError_le_maximal (a b : ℕ → ℂ) (M q : ℕ) [NeZero q]
    (ρ : (ZMod q)ˣ) :
    ‖ratioError (Icc 1 M) (Icc 1 M) a b q ρ‖ ≤ maximalRatioError a b M q := by
  unfold maximalRatioError
  exact le_ciSup (Set.finite_range (fun ρ : (ZMod q)ˣ ↦
    ‖ratioError (Icc 1 M) (Icc 1 M) a b q ρ‖)).bddAbove ρ

theorem weighted_maximalRatioError_le (M q : ℕ) [NeZero q] (w v a b : ℕ → ℂ) :
    maximalRatioError (fun n ↦ w n * a n) (fun n ↦ v n * b n) M q ≤
      ∑ k ∈ Icc 1 M, ∑ l ∈ Icc 1 M, (‖prefixAtom w M k‖ * ‖prefixAtom v M l‖) *
        maximalRatioError (prefixCoefficient k a) (prefixCoefficient l b) M q := by
  classical
  change (⨆ ρ : (ZMod q)ˣ,
    ‖ratioError (Icc 1 M) (Icc 1 M) (fun n ↦ w n * a n) (fun n ↦ v n * b n) q ρ‖) ≤ _
  apply ciSup_le
  intro ρ
  rw [weighted_ratioError_eq_prefix_atoms]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_ratioError_le_maximal _ _ M q ρ) (by positivity)

/-- The finite ratio average pays exactly the two prefix variation norms. -/
theorem weighted_ratioMean_le (M H : ℕ) (w v a b : ℕ → ℂ) (B : ℝ)
    (hB : ∀ k ∈ Icc 1 M, ∀ l ∈ Icc 1 M,
      ratioMean (prefixCoefficient k a) (prefixCoefficient l b) M H ≤ B) :
    ratioMean (fun n ↦ w n * a n) (fun n ↦ v n * b n) M H ≤
      (∑ k ∈ Icc 1 M, ‖prefixAtom w M k‖) *
        (∑ l ∈ Icc 1 M, ‖prefixAtom v M l‖) * B := by
  classical
  calc
    _ ≤ ∑ q ∈ Icc 1 H, ∑ k ∈ Icc 1 M, ∑ l ∈ Icc 1 M,
        (‖prefixAtom w M k‖ * ‖prefixAtom v M l‖) *
          maximalRatioError (prefixCoefficient k a) (prefixCoefficient l b) M q := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
      exact weighted_maximalRatioError_le M q w v a b
    _ = ∑ k ∈ Icc 1 M, ∑ l ∈ Icc 1 M,
        (‖prefixAtom w M k‖ * ‖prefixAtom v M l‖) *
          ratioMean (prefixCoefficient k a) (prefixCoefficient l b) M H := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [sum_comm]
      simp only [ratioMean, mul_sum]
    _ ≤ ∑ k ∈ Icc 1 M, ∑ l ∈ Icc 1 M,
        (‖prefixAtom w M k‖ * ‖prefixAtom v M l‖) * B := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_left (hB k hk l hl) (by positivity)
    _ = _ := by rw [sum_mul_sum]; simp only [sum_mul]

end

end Erdos287.PairPrimeMoment
