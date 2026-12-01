import Erdos287.ClassicalDI.Threshold.ErrorPowers

/-! Finite inner-box families with their actual nonnegative masses. -/

namespace Erdos287.ClassicalDI.Threshold

theorem typeII_error_le_typeI_error {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    Real.exp (-(v ^ (1 / 16 : ℝ)) / 40) ≤ Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) := by
  have hr := separated_power_ratio hv (a := 1 / 16) (b := 1 / 30) (e := 4)
    (by norm_num) (by norm_num)
  norm_num at hr
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 2 ^ 1000).trans hv
  linarith [Real.rpow_nonneg hv0 (1 / 30 : ℝ)]

theorem finite_inner_box_budget {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    {x v : ℝ} (hx : 0 ≤ x) (hv : (2 : ℝ) ^ 1000 ≤ v)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : ∑ i ∈ s, w i ≤ Real.exp (12 * v ^ (1 / 100 : ℝ)))
    (hbox : ∀ i ∈ s, ‖f i‖ ≤ w i * x * Real.exp (-(v ^ (1 / 30 : ℝ)) / 4)) :
    ‖∑ i ∈ s, f i‖ ≤ x * Real.exp (-(v ^ (1 / 100 : ℝ)) / 4) := by
  calc
    _ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * x * Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) :=
      Finset.sum_le_sum hbox
    _ = (∑ i ∈ s, w i) * x * Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ Real.exp (12 * v ^ (1 / 100 : ℝ)) * x * Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass hx) (Real.exp_nonneg _)
    _ = x * (Real.exp (12 * v ^ (1 / 100 : ℝ)) * Real.exp (-(v ^ (1 / 30 : ℝ)) / 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (typeI_box_family_payment hv) hx

theorem finite_mixed_inner_box_budget {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f : ι → ℂ) (isTypeI : ι → Prop) [DecidablePred isTypeI] {x v : ℝ}
    (hx : 0 ≤ x) (hv : (2 : ℝ) ^ 1000 ≤ v) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : ∑ i ∈ s, w i ≤ Real.exp (12 * v ^ (1 / 100 : ℝ)))
    (hbox : ∀ i ∈ s, ‖f i‖ ≤ w i * x *
      if isTypeI i then Real.exp (-(v ^ (1 / 30 : ℝ)) / 4)
      else Real.exp (-(v ^ (1 / 16 : ℝ)) / 40)) :
    ‖∑ i ∈ s, f i‖ ≤ x * Real.exp (-(v ^ (1 / 100 : ℝ)) / 4) := by
  apply finite_inner_box_budget s w f hx hv hw hmass
  intro i hi
  apply (hbox i hi).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i hi) hx)
  split
  · exact le_refl _
  · exact typeII_error_le_typeI_error hv

end Erdos287.ClassicalDI.Threshold
