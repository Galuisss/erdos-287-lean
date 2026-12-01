import Erdos287.SpectralKernel.Wronskian
import Erdos287.SpectralKernel.WhittakerTail

/-! Classification of polynomially bounded genuine eigenfunction coefficients by the K solution. -/

namespace Erdos287.SpectralKernel

noncomputable section

open Filter Set
open scoped Topology

theorem tendsto_whittakerWronskian_of_linear_growth {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
    {c c' : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ C * y ∧ ‖c' y‖ ≤ C * y) :
    Tendsto (whittakerWronskian r a c c') atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ => y * whittaker r a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittaker r 1 ha
  have h1 : Tendsto (fun y : ℝ => y * whittakerDerivative r a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittakerDerivative hr ha 1
  have hm : Tendsto (fun y : ℝ => C * (|y * whittakerDerivative r a y| + |y * whittaker r a y|))
      atTop (𝓝 0) := by
    simpa only [abs_zero, zero_add, mul_zero] using (h1.abs.add h0.abs).const_mul C
  apply squeeze_zero_norm' ?_ hm
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  have hy0 : 0 ≤ y := by linarith
  calc
    _ ≤ ‖c y * (whittakerDerivative r a y : ℂ)‖ + ‖c' y * (whittaker r a y : ℂ)‖ := norm_sub_le _ _
    _ = ‖c y‖ * |whittakerDerivative r a y| + ‖c' y‖ * |whittaker r a y| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (C * y) * |whittakerDerivative r a y| + (C * y) * |whittaker r a y| :=
      add_le_add (mul_le_mul_of_nonneg_right hy.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _))
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hy0]; ring

theorem eq_mul_whittaker_of_linear_growth {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    {c c' : ℝ → ℂ} (hc : ∀ y, 0 < y → HasDerivAt c (c' y) y)
    (hc' : ∀ y, 0 < y → HasDerivAt c'
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) * c y) y)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ C * y ∧ ‖c' y‖ ≤ C * y) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * ((Real.sqrt y * K r (a * y) : ℝ) : ℂ) := by
  obtain ⟨W, hW⟩ := whittakerWronskian_constant hr hr' ha hc hc'
  have ht := tendsto_whittakerWronskian_of_linear_growth hr ha hC hbound
  have heq : whittakerWronskian r a c c' =ᶠ[atTop] fun _ => W := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hW y hy
  have hw0 : W = 0 := tendsto_nhds_unique tendsto_const_nhds (ht.congr' heq)
  obtain ⟨ρ, hρ⟩ := eq_mul_whittaker_of_wronskian_zero hr ha hc
    (fun y hy => (hW y hy).trans hw0)
  exact ⟨ρ, fun y hy => by simpa only [whittaker_eq_sqrt] using hρ y hy⟩

end

end Erdos287.SpectralKernel
