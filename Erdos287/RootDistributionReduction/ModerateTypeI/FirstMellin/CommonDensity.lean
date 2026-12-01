import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RowCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem typeIFirstPrincipalMellinRow_cauchy_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (A : ℤ) (z : ℕ) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2)⁻¹ *
      ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ^ 2) := by
  let B := ∑ p ∈ typeIFirstRowCarrier R H F α β, ‖squarefreeArithmeticFactor f (d * p.1)‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hrow : Continuous (fun ξ : ℝ ↦ typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z) := by
    unfold typeIFirstPrincipalMellinRow typeIFirstMellinColumn geometricMellinPhase
    fun_prop
  have hbase : Continuous (fun ξ : ℝ ↦ 1 + ξ ^ 2) := continuous_const.add (continuous_id.pow 2)
  have hk : Continuous (fun ξ : ℝ ↦ (1 + ξ ^ 2)⁻¹) := hbase.inv₀
    (fun ξ ↦ ne_of_gt (by nlinarith only [sq_nonneg ξ] : (0 : ℝ) < 1 + ξ ^ 2))
  apply (integrable_inv_one_add_sq.mul_const (B ^ 2)).mono'
  · exact (hk.mul (hrow.norm.pow 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _)
        (typeIFirstPrincipalMellinRow_norm_le f d R₀ H₀ ξ hR₀ R H hR F α β c A z) 2

 theorem typeIFirstPrincipalFourierRow_common_cauchy (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ C₀ τ a a₀ : ℝ) (hR₀ : 0 < R₀) (ha : |a₀| ≤ |a|)
    (R H : Finset ℕ) (hR : ∀ r ∈ R, (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2)
    (hH : ∀ h ∈ H, (h : ℝ) / H₀ ∈ Icc (1 : ℝ) 2)
    (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (hc : (c : ℝ) / C₀ ∈ Icc (1 : ℝ) 2)
    (A : ℤ) (z : ℕ) :
    ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A z‖ ^ 2 ≤
      (2 * fixedSourceConstant ^ 13 * (1 + |τ|) ^ (24 : ℕ) / (1 + |a₀|) ^ 4) *
        ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ *
          ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hr (r : ℕ) (hr : r ∈ R) : 0 < r ∧ R₀ ≤ r := by
    have hh := (le_div_iff₀ hR₀).mp (hR r hr).1
    have hle : R₀ ≤ r := by simpa only [one_mul] using hh
    exact ⟨by exact_mod_cast hR₀.trans_le hle, hle⟩
  let B₁ := fixedSourceConstant ^ 7 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a₀|) ^ 2
  let B₂ := 2 * fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a₀|) ^ 2
  have hl1 : (∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖) ≤ B₁ := by
    apply (typeIFirstMellinDensity_l1_fixed τ a).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [ha]) 2)
  have hen (ξ : ℝ) : ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ ≤ B₂ * (1 + ξ ^ 2)⁻¹ := by
    apply (typeIFirstMellinDensity_envelope_fixed τ a ξ).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [ha]) 2)
  have hInt : (∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
      ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ^ 2) ≤
      B₂ * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ *
        ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono (typeIFirstPrincipalMellinRow_norm_density_integrable f d R₀ H₀ τ a hR₀.le R H hr F α β c A z 2)
      ((typeIFirstPrincipalMellinRow_cauchy_integrable f d R₀ H₀ hR₀.le R H hr F α β c A z).const_mul B₂)
    intro ξ
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hen ξ)
      (sq_nonneg ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖)
  apply (typeIFirstPrincipalFourierRow_weighted_cauchy f d R₀ H₀ C₀ τ a hR₀ R H hR hH F α β c hc A z).trans
  apply (mul_le_mul hl1 hInt (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) (by dsimp [B₁]; positivity)).trans_eq
  rw [← mul_assoc]
  congr 1
  dsimp [B₁, B₂]
  field_simp

end

end Erdos287.PairPrimeMoment
