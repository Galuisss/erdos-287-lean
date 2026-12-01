import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelProduct
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OmegaSingle

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

/-!
The four labels are q₁,r₁,q₂,r₂. The q-label divides the actual product
of affine factors, and the r-label divides the actual quotient |(u*n-a)/s|.
-/

theorem Region.large_omega_four_labels {ι : Type*} (R : Region ι)
    (J : ℕ) (T : ℝ) (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, L z ⊆ squarefreeLabelTuples (R.labelValue z))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hbudget : R.exponent + J + 3 ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (fun d => ∃ r, T < (omega (d r) : ℝ)),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ) - T) := by
  calc
    _ ≤ ∑ z ∈ R.domain, Real.exp (-T) *
        R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (R.exponent + J + 3) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← Finset.sum_mul]
      calc
        _ ≤ (Real.exp (-T) * (∏ r, ((R.labelValue z r).divisors.card : ℝ)) ^ (J + 3)) *
            R.indexWeight z := mul_le_mul_of_nonneg_right
          (large_omega_subtuple_coefficient_sum _ J T (L z) (hL z hz) (c z) (hc z hz))
          (R.weight_nonneg _ _ _ _)
        _ ≤ (Real.exp (-T) * R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (J + 3)) *
            R.indexWeight z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
            (R.label_divisor_product_le_baseWeight hz) _) (Real.exp_nonneg _))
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

theorem Region.large_omega_four_labels_M26 {ι : Type*} (R : Region ι)
    (J : ℕ) (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, L z ⊆ squarefreeLabelTuples (R.labelValue z))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hbudget : R.exponent + J + 3 ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
        (fun d => ∃ r, (Real.log R.x) ^ (1 / 3 : ℝ) < (omega (d r) : ℝ)),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hv : (10 : ℝ) ^ 24 ≤ Real.log R.x := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      log_ge_one_e24_of_quarter R.common_start
  exact (R.large_omega_four_labels J _ L hL c hc hbudget).trans
    (mul_le_mul_of_nonneg_left (omega_exponential_budget hv) R.volume_nonneg)

theorem Region.large_omega_four_divisor_labels_M26 {ι : Type*} (R : Region ι)
    (J : ℕ) (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r,
      d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hbudget : R.exponent + J + 3 ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
        (fun d => ∃ r, (Real.log R.x) ^ (1 / 3 : ℝ) < (omega (d r) : ℝ)),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) :=
  R.large_omega_four_labels_M26 J L (fun z hz => R.labels_subset hz (L z) (hL z hz)) c hc hbudget

theorem Region.large_omega_four_label_product_M26 {ι : Type*} (R : Region ι)
    (J : ℕ) (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r,
      d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : LabelRole → Index → ℕ → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, ‖c r z (d r)‖ ≤ ((d r).divisors.card : ℝ) ^ J)
    (hbudget : R.exponent + J + 3 ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
        (fun d => ∃ r, (Real.log R.x) ^ (1 / 3 : ℝ) < (omega (d r) : ℝ)),
      (∏ r, ‖c r z (d r)‖) * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := R.large_omega_four_divisor_labels_M26 J L hL (fun z d => ∏ r, c r z (d r))
    (fun z hz d hd => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hc z hz d hd r)) hbudget
  simpa only [norm_prod] using hh

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
