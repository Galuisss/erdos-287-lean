import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.WeightedCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem typeIFirstPrincipalMellinRow_norm_le (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (hR₀ : 0 ≤ R₀) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (A : ℤ) (z : ℕ) :
    ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ≤
      ∑ p ∈ typeIFirstRowCarrier R H F α β, ‖squarefreeArithmeticFactor f (d * p.1)‖ := by
  apply norm_sum_le_of_le
  intro p hp
  have hr := hR p.1 (mem_product.mp (mem_filter.mp hp).1).1
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (typeIFirstPrincipalPhase_norm_le d c A z p.1 p.2) (norm_nonneg _)).trans
    (by rw [mul_one]; exact typeIFirstMellinColumn_norm_le f d R₀ H₀ ξ p.1 p.2 hR₀ hr.1 hr.2)

 theorem typeIFirstPrincipalMellinRow_norm_density_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ τ a : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (A : ℤ) (z : ℕ) (j : ℕ) :
    Integrable (fun ξ : ℝ ↦ ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
      ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ^ j) := by
  let B := ∑ p ∈ typeIFirstRowCarrier R H F α β, ‖squarefreeArithmeticFactor f (d * p.1)‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hρ : Continuous (typeIFirstMellinDensity DICutoff.order τ a) :=
    (𝓕 (typeIFirstFourierSchwartz DICutoff.order τ a)).continuous
  have hrow : Continuous (fun ξ : ℝ ↦ typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z) := by
    unfold typeIFirstPrincipalMellinRow typeIFirstMellinColumn geometricMellinPhase
    fun_prop
  apply ((typeIFirstMellinDensity_integrable DICutoff.order τ a).norm.mul_const (B ^ j)).mono'
  · exact (hρ.norm.mul (hrow.norm.pow j)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (typeIFirstPrincipalMellinRow_norm_le f d R₀ H₀ ξ hR₀ R H hR F α β c A z) j)
        (norm_nonneg _)

 theorem typeIFirstPrincipalFourierRow_weighted_cauchy (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ C₀ τ a : ℝ) (hR₀ : 0 < R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2)
    (hH : ∀ h ∈ H, (h : ℝ) / H₀ ∈ Icc (1 : ℝ) 2)
    (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (hc : (c : ℝ) / C₀ ∈ Icc (1 : ℝ) 2)
    (A : ℤ) (z : ℕ) :
    ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A z‖ ^ 2 ≤
      (∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖) *
        ∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
          ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ ^ 2 := by
  have hr (r : ℕ) (hr : r ∈ R) : 0 < r ∧ R₀ ≤ r := by
    have h := (le_div_iff₀ hR₀).mp (hR r hr).1
    refine ⟨?_, by simpa only [one_mul] using h⟩
    have hp : (0 : ℝ) < r := hR₀.trans_le (by simpa only [one_mul] using h)
    exact_mod_cast hp
  have hI₁ := typeIFirstPrincipalMellinRow_norm_density_integrable f d R₀ H₀ τ a hR₀.le R H hr F α β c A z 1
  have hI₂ := typeIFirstPrincipalMellinRow_norm_density_integrable f d R₀ H₀ τ a hR₀.le R H hr F α β c A z 2
  simp only [pow_one] at hI₁
  have hn : ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A z‖ ≤
      ∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
        ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ := by
    rw [typeIFirstPrincipalFourierRow_mellin f d R₀ H₀ C₀ τ a R H hR hH F α β c hc A z]
    convert norm_integral_le_integral_norm _ using 1
    congr 1
    funext ξ
    simp only [norm_mul, geometricMellinPhase_norm, one_mul, mul_comm]
  calc
    _ ≤ (∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
        ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖) ^ 2 := by
      have hnon : 0 ≤ ∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
          ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z‖ :=
        integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith only [hn, hnon, norm_nonneg (typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A z)]
    _ ≤ _ := integral_weighted_sq_cauchy _ _ (fun _ ↦ norm_nonneg _)
      (typeIFirstMellinDensity_integrable DICutoff.order τ a).norm hI₁ hI₂

end

end Erdos287.PairPrimeMoment
