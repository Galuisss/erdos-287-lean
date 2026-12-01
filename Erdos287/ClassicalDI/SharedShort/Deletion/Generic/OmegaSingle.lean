import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelValues
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.GcdDecay

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem Region.large_omega_single_label {ι : Type*} (R : Region ι)
    (b : Bool) (j : Fin 2 ⊕ ι) (hj : j ∈ dispersionFactorSet R.factors)
    (J : ℕ) (T : ℝ) (c : Index → ℕ → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ squarefreeDivisors (R.factorValue z b j),
      ‖c z d‖ ≤ (d.divisors.card : ℝ) ^ J)
    (hbudget : R.exponent + J + 3 ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ largeOmegaDivisors (R.factorValue z b j) T,
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ) - T) := by
  calc
    _ ≤ ∑ z ∈ R.domain, Real.exp (-T) *
        R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (R.exponent + J + 3) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← Finset.sum_mul]
      calc
        _ ≤ (Real.exp (-T) * ((R.factorValue z b j).divisors.card : ℝ) ^ (J + 3)) *
            R.indexWeight z := mul_le_mul_of_nonneg_right
          (large_omega_coefficient_sum _ J T (c z) (hc z hz)) (R.weight_nonneg _ _ _ _)
        _ ≤ (Real.exp (-T) * R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (J + 3)) *
            R.indexWeight z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (R.factor_divisor_le_baseWeight hz b hj) _) (Real.exp_nonneg _))
          (R.weight_nonneg _ _ _ _)
        _ = _ := by
          unfold Region.indexWeight Region.weight
          rw [show R.exponent + J + 3 = (J + 3) + R.exponent by omega, pow_add]
          ring
    _ = Real.exp (-T) * ∑ z ∈ R.domain,
        R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (R.exponent + J + 3) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-T) * (R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_left (R.base_moment _ hbudget) (Real.exp_nonneg _)
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring

theorem omega_exponential_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 3 : ℝ)) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 8) := by
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hp : v ^ (1 / 4 : ℝ) ≤ v ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  calc
    _ ≤ Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hp])
    _ ≤ 40000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) := by
      linarith only [Real.exp_nonneg (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))]
    _ ≤ Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := rough_exponential_budget hv
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh := Real.rpow_nonneg (by linarith only [hv1] : 0 ≤ v) (1 / 16 : ℝ)
      linarith only [hh])

theorem Region.large_omega_single_label_M26 {ι : Type*} (R : Region ι)
    (b : Bool) (j : Fin 2 ⊕ ι) (hj : j ∈ dispersionFactorSet R.factors)
    (J : ℕ) (c : Index → ℕ → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ squarefreeDivisors (R.factorValue z b j),
      ‖c z d‖ ≤ (d.divisors.card : ℝ) ^ J)
    (hbudget : R.exponent + J + 3 ≤ sieveDimension) :
    (∑ z ∈ R.domain,
      ∑ d ∈ largeOmegaDivisors (R.factorValue z b j) ((Real.log R.x) ^ (1 / 3 : ℝ)),
        ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hv : (10 : ℝ) ^ 24 ≤ Real.log R.x := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      log_ge_one_e24_of_quarter R.common_start
  exact (R.large_omega_single_label b j hj J _ c hc hbudget).trans
    (mul_le_mul_of_nonneg_left (omega_exponential_budget hv) R.volume_nonneg)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
