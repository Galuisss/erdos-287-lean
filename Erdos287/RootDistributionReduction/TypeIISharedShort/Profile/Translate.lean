module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.DoubleFourier

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

def typeIISharedTranslate (ψ : 𝓢(ℝ, ℂ)) (δ : ℝ) : 𝓢(ℝ, ℂ) := ψ.compSubConstCLM ℂ (-δ)

theorem typeIISharedTranslate_apply (ψ : 𝓢(ℝ, ℂ)) (δ x : ℝ) :
    typeIISharedTranslate ψ δ x = ψ (x + δ) := by
  simp only [typeIISharedTranslate, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

theorem typeIISharedTranslate_fourier (ψ : 𝓢(ℝ, ℂ)) (δ ξ : ℝ) :
    (𝓕 (typeIISharedTranslate ψ δ)) ξ = typeIISharedExp (δ * ξ) * (𝓕 ψ) ξ := by
  have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) (ψ : ℝ → ℂ) δ) ξ
  change (𝓕 ((ψ : ℝ → ℂ) ∘ fun x : ℝ => x + δ)) ξ =
    Real.fourierChar (inner ℝ δ ξ) • (𝓕 (ψ : ℝ → ℂ)) ξ at ht
  have hf : ((typeIISharedTranslate ψ δ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      (ψ : ℝ → ℂ) ∘ fun x : ℝ => x + δ := by
    funext x
    exact typeIISharedTranslate_apply ψ δ x
  rw [SchwartzMap.fourier_coe, hf, ht]
  simp only [Real.inner_apply, Circle.smul_def, Real.fourierChar_apply,
    typeIISharedExp, mul_assoc, SchwartzMap.fourier_coe, smul_eq_mul]

theorem typeIISharedTranslate_fourier_norm (ψ : 𝓢(ℝ, ℂ)) (δ ξ : ℝ) :
    ‖(𝓕 (typeIISharedTranslate ψ δ)) ξ‖ = ‖(𝓕 ψ) ξ‖ := by
  rw [typeIISharedTranslate_fourier, norm_mul, typeIISharedExp_norm, one_mul]

theorem typeIISharedTranslate_support (ψ : 𝓢(ℝ, ℂ))
    (hψ : Function.support (ψ : ℝ → ℂ) ⊆ Icc (1 / 2 : ℝ) 5) {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    Function.support (typeIISharedTranslate ψ δ : ℝ → ℂ) ⊆ Ioc (0 : ℝ) 6 := by
  intro x hx
  have hψx : ψ (x + δ) ≠ 0 := by
    simpa only [Function.mem_support, typeIISharedTranslate_apply] using hx
  have hs := hψ hψx
  have hl := abs_le.mp hδ
  exact mem_Ioc.mpr ⟨by linarith only [hs.1, hl.2], by linarith only [hs.2, hl.1]⟩

end
end Erdos287.PairPrimeMoment
