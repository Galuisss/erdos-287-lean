import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioSchur
import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskMaximal
import Erdos287.RootDistributionReduction.UnitRootLabelMoments.RatioFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open _root_.BombieriVinogradov.VaughanMeanValue
open scoped Classical

/-- Cauchy preserves the L¹ cancellation while paying arbitrary divisor weights harmonically. -/
theorem divisor_weighted_sum_sq_le (E : ℕ → ℝ) (H J : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ q ∈ Icc 1 H, 0 ≤ E q)
    (hpoint : ∀ q ∈ Icc 1 H, E q ≤ C * (q.divisors.card : ℝ) / q) :
    (∑ q ∈ Icc 1 H, (q.divisors.card : ℝ) ^ J * E q) ^ 2 ≤
      C * (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * (∑ q ∈ Icc 1 H, E q) := by
  have hs := sum_mul_sq_le_sq_mul_sq (Icc 1 H)
    (fun q => (q.divisors.card : ℝ) ^ J * Real.sqrt (E q))
    (fun q => Real.sqrt (E q))
  have hl : (∑ q ∈ Icc 1 H,
      ((q.divisors.card : ℝ) ^ J * Real.sqrt (E q)) * Real.sqrt (E q)) =
      ∑ q ∈ Icc 1 H, (q.divisors.card : ℝ) ^ J * E q := by
    apply sum_congr rfl
    intro q hq
    rw [mul_assoc, Real.mul_self_sqrt (hE q hq)]
  have hr : (∑ q ∈ Icc 1 H, Real.sqrt (E q) ^ 2) = ∑ q ∈ Icc 1 H, E q := by
    apply sum_congr rfl
    intro q hq
    exact Real.sq_sqrt (hE q hq)
  have hf : (∑ q ∈ Icc 1 H, ((q.divisors.card : ℝ) ^ J * Real.sqrt (E q)) ^ 2) ≤
      C * (1 + Real.log H) ^ (2 ^ (2 * J + 1)) := by
    calc
      _ = ∑ q ∈ Icc 1 H, (q.divisors.card : ℝ) ^ (2 * J) * E q := by
        apply sum_congr rfl
        intro q hq
        rw [mul_pow, Real.sq_sqrt (hE q hq), ← pow_mul]
        congr 2 <;> omega
      _ ≤ ∑ q ∈ Icc 1 H, C * ((q.divisors.card : ℝ) ^ (2 * J + 1) / q) := by
        apply sum_le_sum
        intro q hq
        apply (mul_le_mul_of_nonneg_left (hpoint q hq) (by positivity)).trans_eq
        rw [pow_succ]
        ring
      _ = C * (∑ q ∈ Icc 1 H, (q.divisors.card : ℝ) ^ (2 * J + 1) / q) :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratioDivisorHarmonic_nat_le H (2 * J + 1)) hC
  rw [hl, hr] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hf (sum_nonneg hE))

/-- The concrete divisor-weighted ratio average. -/
def divisorWeightedRatioMean (a b : ℕ → ℂ) (M H J : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 H, (q.divisors.card : ℝ) ^ J * maximalRatioError a b M q

theorem maximalRatioError_schur (a b : ℕ → ℂ) (M q : ℕ) (hq : 0 < q)
    (hqM : q ≤ M) :
    maximalRatioError a b M q ≤ (3 * M * (q.divisors.card : ℝ) / q) *
      (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  unfold maximalRatioError
  apply ciSup_le
  intro ρ
  exact ratioError_norm_schur M q hq hqM ρ a b

/-- Weighted B2 from the actual unweighted cancellation and a genuine L² Schur estimate. -/
theorem divisorWeightedRatioMean_sq_le (a b : ℕ → ℂ) (M H J : ℕ) (hHM : H ≤ M) :
    divisorWeightedRatioMean a b M H J ^ 2 ≤
      (3 * M * (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M))) *
        (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * ratioMean a b M H := by
  apply divisor_weighted_sum_sq_le
    (maximalRatioError a b M) H J _ (by positivity)
  · intro q hq
    letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
    exact maximalRatioError_nonneg a b M q
  · intro q hq
    apply (maximalRatioError_schur a b M q (mem_Icc.mp hq).1
      ((mem_Icc.mp hq).2.trans hHM)).trans_eq
    ring

end
end Erdos287.PairPrimeMoment
