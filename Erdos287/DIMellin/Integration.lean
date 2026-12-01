import Erdos287.RootDistributionReduction.PlaneFourierWeight

/-! The exact full-plane Cauchy density and its explicit integration cost. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory PairPrimeMoment

theorem integrable_and_norm_integral_le_kernel {f : ℂ → ℂ} {C : ℝ}
    (hf : Continuous f) (hbound : ∀ ξ, ‖f ξ‖ ≤ C * planeCauchyKernel ξ) :
    Integrable f ∧ ‖∫ ξ : ℂ, f ξ‖ ≤ C * Real.pi ^ 2 := by
  have hi : Integrable f := (planeCauchyKernel_integrable.const_mul C).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ξ : ℂ, ‖f ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℂ, C * planeCauchyKernel ξ := integral_mono hi.norm
      (planeCauchyKernel_integrable.const_mul C) hbound
    _ = _ := by rw [integral_const_mul, planeCauchyKernel_integral]

lemma mellin_numeric_constant : (16 : ℝ) * Real.exp 3100000 ≤ Real.exp 3200000 := by
  have hh : (16 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp (100000 : ℝ)]
  calc
    _ ≤ Real.exp 100000 * Real.exp 3100000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

theorem integrable_and_norm_integral_le_exp {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Continuous f) (hbound : ∀ ξ, ‖f ξ‖ ≤ Real.exp 3100000 * C * planeCauchyKernel ξ) :
    Integrable f ∧ ‖∫ ξ : ℂ, f ξ‖ ≤ Real.exp 3200000 * C := by
  have hh := integrable_and_norm_integral_le_kernel hf hbound
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_nonneg]
  calc
    _ ≤ Real.exp 3100000 * C * 16 := mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = (16 * Real.exp 3100000) * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mellin_numeric_constant hC

end
end Erdos287.DIMellin
