import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineQuotientEnumeration
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OverlapNumerics

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem Region.affineQuotient_enumeration_weight_bound {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ}
    (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y) (hEY : ∀ e ∈ E, Y < e)
    (hsq : ∀ e ∈ E, Squarefree e)
    (hA : ∀ e ∈ E, ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ e ∈ E, ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ e ∈ E, ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ e ∈ E, ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M)
    (H : ℕ) (hH : 2 * H + 1 ≤ sieveDimension) :
    (∑ t ∈ R.affineQuotientEnumeration E, R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let v := Real.log R.x
  let W := fun t : OverlapIndex => R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H
  have hv : (10 : ℝ) ^ 24 ≤ v := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using log_ge_one_e24_of_quarter R.common_start
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le hY
  have hinv : 1 / Y ≤ Real.exp (-(v ^ (1 / 16 : ℝ))) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hY
  have hR := R.volume_nonneg
  have hnonneg (t : OverlapIndex) (ht : t ∈ R.affineQuotientEnumeration E) : 0 ≤ W t := by
    have hz := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1
    exact pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (R.baseWeight_ge_one hz)) H
  have hm : ∑ t ∈ R.affineQuotientEnumeration E, W t ^ 2 ≤ R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) := by
    simpa only [W, ← pow_mul, Nat.mul_comm H 2] using R.affineQuotient_enumeration_moment E (2 * H) hH
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R.affineQuotientEnumeration E) (fun _ => (1 : ℝ)) W
  have hc' : (∑ t ∈ R.affineQuotientEnumeration E, W t) ^ 2 ≤
      ((R.affineQuotientEnumeration E).card : ℝ) * ∑ t ∈ R.affineQuotientEnumeration E, W t ^ 2 := by simpa using hc
  have hcount := R.affineQuotient_enumeration_card E hE hYpos hEY hsq hA hB hroot hgeom
  have hb₁ := overlap_two_error_budget hv
  have hb₂ := density_two_error_budget hv
  have hsqW : (∑ t ∈ R.affineQuotientEnumeration E, W t) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ ((R.affineQuotientEnumeration E).card : ℝ) * (R.volume * Real.exp (v ^ (1 / 1000 : ℝ))) :=
        hc'.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
      _ ≤ (10000 * (R.volume / Y + R.M * R.V) * Real.exp (v ^ (1 / 1000 : ℝ))) *
          (R.volume * Real.exp (v ^ (1 / 1000 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg hR (Real.exp_nonneg _))
      _ = R.volume * (10000 * (R.volume / Y) + 10000 * R.M * R.V) *
          Real.exp (2 * v ^ (1 / 1000 : ℝ)) := by
        rw [show 2 * v ^ (1 / 1000 : ℝ) = v ^ (1 / 1000 : ℝ) + v ^ (1 / 1000 : ℝ) by ring, Real.exp_add]
        ring
      _ ≤ R.volume * (10000 * R.volume * Real.exp (-(v ^ (1 / 16 : ℝ))) +
          160000 * R.volume * Real.exp (-b5Tau * v)) * Real.exp (2 * v ^ (1 / 1000 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hR
        apply add_le_add _ R.diagonal_density
        simpa only [mul_one_div, mul_div_assoc] using
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) hR)
      _ = R.volume ^ 2 * ((20000 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ)) +
          320000 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - b5Tau * v)) / 2) := by
        simp only [neg_mul, Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hb₁, hb₂]) (sq_nonneg _)
  have heq : (R.volume * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← heq] at hsqW
  exact (sq_le_sq₀ (Finset.sum_nonneg hnonneg) (mul_nonneg hR (Real.exp_nonneg _))).mp hsqW

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
