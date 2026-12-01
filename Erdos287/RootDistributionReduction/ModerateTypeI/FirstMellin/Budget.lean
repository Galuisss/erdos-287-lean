import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Derivatives
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem typeIFirstFourierSchwartz_derivative_l1_fixed (τ a : ℝ) {j : ℕ} (hj : j ≤ 10) :
    (∫ u : ℝ, ‖iteratedDeriv j (typeIFirstFourierSchwartz DICutoff.order τ a : ℝ → ℂ) u‖) ≤
      fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hz : ∀ u : ℝ, u ∉ Icc (-3 : ℝ) 6 →
      ‖iteratedDeriv j (typeIFirstFourierSchwartz DICutoff.order τ a : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    change ‖iteratedDeriv j (typeIFirstFourierProfile DICutoff.order τ a) u‖ = 0
    rw [typeIFirstFourierProfile_derivative_zero DICutoff.order j τ a hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-3 : ℝ) 6, fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
      apply setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      exact typeIFirstFourierProfile_derivative_fixed τ a u hj
    _ = 9 * (fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) := by norm_num
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num [fixedSourceConstant] : (9 : ℝ) ≤ fixedSourceConstant) (by positivity)
    _ = _ := by ring

theorem typeIFirstMellinDensity_envelope_fixed (τ a t : ℝ) :
    ‖typeIFirstMellinDensity DICutoff.order τ a t‖ ≤
      (2 * fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) * (1 + t ^ 2)⁻¹ := by
  let f := typeIFirstFourierSchwartz DICutoff.order τ a
  have hb : ‖𝓕 f t‖ ≤ fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 0) (by norm_num)
  have hw : t ^ 2 * ‖𝓕 f t‖ ≤ fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
    simpa only [sq_abs] using (schwartz_fourier_weighted_bound f 2 t).trans
      (typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 2) (by norm_num))
  change ‖𝓕 f t‖ ≤ _
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  calc
    _ = ‖𝓕 f t‖ + t ^ 2 * ‖𝓕 f t‖ := by ring
    _ ≤ (fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) +
        (fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) := add_le_add hb hw
    _ = _ := by ring

theorem typeIFirstMellinDensity_l1_fixed (τ a : ℝ) :
    (∫ t : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a t‖) ≤
      fixedSourceConstant ^ 7 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hπ : 2 * Real.pi ≤ fixedSourceConstant := (by linarith only [Real.pi_lt_four] : 2 * Real.pi ≤ 8).trans
    (by norm_num [fixedSourceConstant] : (8 : ℝ) ≤ fixedSourceConstant)
  calc
    _ ≤ ∫ t : ℝ, (2 * fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) * (1 + t ^ 2)⁻¹ := by
      apply integral_mono_ae (typeIFirstMellinDensity_integrable DICutoff.order τ a).norm
        (integrable_inv_one_add_sq.const_mul _)
      exact Filter.Eventually.of_forall (typeIFirstMellinDensity_envelope_fixed τ a)
    _ = (2 * fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ = (2 * Real.pi) * (fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) := by ring
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right hπ (by positivity)
    _ = _ := by ring

theorem typeIFirstMellinDensity_l1_exp (τ a : ℝ) :
    (∫ t : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a t‖) ≤
      Real.exp 1000000 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hC : fixedSourceConstant ^ (7 : ℕ) ≤ Real.exp 1000000 :=
    (pow_le_pow_right₀ fixedSourceConstant_one_le (by norm_num : (7 : ℕ) ≤ 15)).trans fixedSourceConstant_pow_fifteen
  exact (typeIFirstMellinDensity_l1_fixed τ a).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))

end

end Erdos287.PairPrimeMoment
