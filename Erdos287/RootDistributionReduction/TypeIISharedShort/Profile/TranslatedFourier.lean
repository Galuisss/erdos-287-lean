module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Translate

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

def typeIISharedTranslatedKernel (ψ : 𝓢(ℝ, ℂ)) (δ a j h z v : ℝ) : ℂ :=
  typeIISharedDoubleKernel ψ a j h z v * typeIISharedExp (δ * (a * v))

theorem typeIISharedTranslatedKernel_norm (ψ : 𝓢(ℝ, ℂ)) (δ a j h z v : ℝ) :
    ‖typeIISharedTranslatedKernel ψ δ a j h z v‖ = ‖typeIISharedDoubleKernel ψ a j h z v‖ := by
  rw [typeIISharedTranslatedKernel, norm_mul, typeIISharedExp_norm, mul_one]

theorem typeIISharedTranslatedKernel_integrable (ψ : 𝓢(ℝ, ℂ)) (δ : ℝ) {a : ℝ}
    (ha : a ≠ 0) (j h U : ℝ) :
    Integrable (fun p : ℝ × ℝ => typeIISharedTranslatedKernel ψ δ a j h p.1 p.2)
      ((volume.restrict (Ioc 0 U)).prod volume) := by
  apply (typeIISharedDoubleKernel_integrable ψ ha j h U).norm.mono'
  · apply Continuous.aestronglyMeasurable
    unfold typeIISharedTranslatedKernel typeIISharedDoubleKernel typeIISharedExp
    fun_prop
  · exact Filter.Eventually.of_forall fun p => (typeIISharedTranslatedKernel_norm ψ δ a j h p.1 p.2).le

theorem typeIIShared_double_fourier_translated (ψ : 𝓢(ℝ, ℂ))
    (hψ : Function.support (ψ : ℝ → ℂ) ⊆ Icc (1 / 2 : ℝ) 5) {δ M C s t j U : ℝ}
    (hδ : |δ| ≤ 1 / 4) (hM : 0 < M) (hC : 0 < C) (hs : 0 < s)
    (ht : t ≠ 0) (hj : j = t * s) (hU : 6 * M / (C * s) ≤ U) (h : ℝ) :
    typeIISharedExp (δ * (M * h / (C * s))) * ((M / (C * s) : ℝ) : ℂ) *
        (𝓕 ψ) (M * h / (C * s)) =
      ∫ z in Ioc 0 U, ∫ v : ℝ, typeIISharedTranslatedKernel ψ δ (M * t / C) j h z v := by
  have hU' : (6 : ℝ) / (C * s / M) ≤ U := by
    have he : (6 : ℝ) / (C * s / M) = 6 * M / (C * s) := by field_simp
    rw [he]
    exact hU
  have hf := typeIIShared_double_fourier (typeIISharedTranslate ψ δ) hM hC hs ht hj
    (typeIISharedTranslate_support ψ hψ hδ) hU' h
  simp_rw [typeIISharedTranslate_fourier] at hf
  calc
    _ = ((M / (C * s) : ℝ) : ℂ) *
        (typeIISharedExp (δ * (M * h / (C * s))) * (𝓕 ψ) (M * h / (C * s))) := by ring
    _ = _ := hf
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        unfold typeIISharedTranslatedKernel typeIISharedDoubleKernel
        ring

end
end Erdos287.PairPrimeMoment
