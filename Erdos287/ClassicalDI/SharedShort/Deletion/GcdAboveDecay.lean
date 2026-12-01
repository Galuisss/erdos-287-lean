import Erdos287.ClassicalDI.SharedShort.Deletion.GcdAboveCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.GcdAboveDecay

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem Generic.Region.gcdAbove_weight_bound {ι : Type*} (R : Generic.Region ι) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.gcdAbove w, R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let v := Real.log R.x
  have hv : (10 : ℝ) ^ 24 ≤ v := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      Generic.log_ge_one_e24_of_quarter R.common_start
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hr : 1 ≤ v ^ (1 / 4 : ℝ) := Real.one_le_rpow hv1 (by norm_num)
  have hexp2 : 2 ≤ Real.exp (v ^ (1 / 4 : ℝ)) := by
    have hh := Real.add_one_le_exp (v ^ (1 / 4 : ℝ))
    linarith only [hr, hh]
  have hw1 : 1 < w := by linarith only [hw, hexp2]
  have hinv : 1 / (w - 1) ≤ 2 * Real.exp (-(v ^ (1 / 4 : ℝ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith only [hw1] : 0 < w - 1) (Real.exp_pos _)).mpr
    linarith only [hw, hexp2]
  have hR := R.volume_nonneg
  have hW : 0 ≤ ∑ z ∈ R.gcdAbove w, R.indexWeight z :=
    Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  have hcount : (R.gcdAbove w).card ≤
      R.volume * (20000 * Real.exp (-(v ^ (1 / 4 : ℝ))) +
        160000 * (2 + v) ^ 2 * Real.exp (-b5Tau * v)) := by
    calc
      _ ≤ 10000 * (R.volume / (w - 1) + R.M * R.V * (2 + v) ^ 2) := R.gcdAbove_card hw1
      _ ≤ 10000 * (R.volume * (2 * Real.exp (-(v ^ (1 / 4 : ℝ)))) +
          (16 * R.volume * Real.exp (-b5Tau * v)) * (2 + v) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv hR
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hd := R.diagonal_density
          linarith only [hd]
      _ = _ := by ring
  have hb₁ := rough_exponential_budget hv
  have hb₂ := density_exponential_budget hv
  have hsq : (∑ z ∈ R.gcdAbove w, R.indexWeight z) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ ((R.gcdAbove w).card : ℝ) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        R.weighted_subset_sq _ (Finset.filter_subset _ _)
      _ ≤ (R.volume * (20000 * Real.exp (-(v ^ (1 / 4 : ℝ))) +
          160000 * (2 + v) ^ 2 * Real.exp (-b5Tau * v))) *
          R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hR) (Real.exp_nonneg _)
      _ = R.volume ^ 2 * ((40000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) +
          320000 * (2 + v) ^ 2 * Real.exp (v ^ (1 / 1000 : ℝ) - b5Tau * v)) / 2) := by
        simp only [neg_mul, Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hb₁, hb₂]) (sq_nonneg _)
  have he : (R.volume * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← he] at hsq
  exact (sq_le_sq₀ hW (mul_nonneg hR (Real.exp_nonneg _))).mp hsq
end
end Erdos287.ClassicalDI.SharedShort.Deletion
