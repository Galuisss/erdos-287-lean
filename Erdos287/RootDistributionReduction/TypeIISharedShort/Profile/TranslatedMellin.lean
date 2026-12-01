import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.TranslatedFourier
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Normalized
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Separated

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

def typeIISharedTranslatedMellinKernel (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (δ M a j h : ℝ) (p : ℝ × ℝ) (z v : ℝ) : ℂ :=
  typeIISharedMellinKernel r g₁ g₂ M a j h p z v * typeIISharedExp (δ * (a * v))

theorem typeIISharedTranslatedMellinKernel_norm (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (δ M a j h : ℝ) (p : ℝ × ℝ) (z v : ℝ) :
    ‖typeIISharedTranslatedMellinKernel r g₁ g₂ δ M a j h p z v‖ =
      ‖typeIISharedMellinKernel r g₁ g₂ M a j h p z v‖ := by
  rw [typeIISharedTranslatedMellinKernel, norm_mul, typeIISharedExp_norm, mul_one]

theorem typeIISharedTranslatedMellinKernel_joint_integrable (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (δ j h U : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      typeIISharedTranslatedMellinKernel DICutoff.order g₁ g₂ δ M (M * t / C) j h q.1 q.2.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hK := typeIISharedMellinKernel_joint_integrable g₁ g₂ hM hT hCmin hC hCC ht htt j h U
  have hPhase : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => typeIISharedExp (δ * (M * t / C * q.2.2))) := by
    unfold typeIISharedExp
    fun_prop
  apply hK.norm.mono'
    ((typeIISharedMellinKernel_joint_continuous DICutoff.order g₁ g₂ M (M * t / C) j h).mul hPhase).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q =>
    (typeIISharedTranslatedMellinKernel_norm DICutoff.order g₁ g₂ δ M (M * t / C) j h q.1 q.2.1 q.2.2).le

theorem typeIIShared_common_profile_translated (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {δ M C s t j U : ℝ} (hδ : |δ| ≤ 1 / 4) (hM : 0 < M) (hC : 0 < C) (hs : 0 < s)
    (ht : t ≠ 0) (hj : j = t * s) (hU : 6 * M / (C * s) ≤ U)
    (q : ℕ) (hq : (q : ℝ) = C * s) (h : ℤ) (p : ℝ × ℝ) :
    typeIISharedExp (δ * (M * ((h : ℝ) / (q : ℝ)))) * commonProductMellinProfile r g₁ g₂ M q h p =
      ∫ z in Ioc 0 U, ∫ v : ℝ, typeIISharedTranslatedMellinKernel r g₁ g₂ δ M (M * t / C) j h p z v := by
  let ψ := twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2))
  have hψ : Function.support (ψ : ℝ → ℂ) ⊆ Icc (1 / 2 : ℝ) 5 := by
    intro x hx
    exact twistedSchwartzPhi_tsupport r _ (subset_tsupport _ hx)
  have hf := typeIIShared_double_fourier_translated ψ hψ hδ hM hC hs ht hj hU h
  have hqC : (q : ℂ) = ((C * s : ℝ) : ℂ) := by exact_mod_cast hq
  have hnorm : (M : ℂ) * (q : ℂ)⁻¹ = ((M / (C * s) : ℝ) : ℂ) := by
    rw [hqC]
    push_cast
    ring
  have hfreq : M * ((h : ℝ) / (q : ℝ)) = M * (h : ℝ) / (C * s) := by rw [hq]; ring
  calc
    _ = productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        (typeIISharedExp (δ * (M * h / (C * s))) * (((M / (C * s) : ℝ) : ℂ)) * (𝓕 ψ) (M * h / (C * s))) := by
      unfold commonProductMellinProfile
      rw [hfreq, ← hnorm]
      ring
    _ = _ := by
      rw [hf, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        unfold typeIISharedTranslatedMellinKernel typeIISharedMellinKernel typeIISharedTranslatedKernel
        ring

theorem typeIIShared_pairProduct_translated (rPhi r : ℕ) {δ M w L R C s t U : ℝ}
    (hδ : |δ| ≤ 1 / 4) (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hC : 0 < C) (hs : 0 < s) (ht : t ≠ 0) (hU : 6 * M / (C * s) ≤ U)
    (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (q : ℕ) (hq : (q : ℝ) = C * s)
    (h : ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hgap : (m : ℝ) - n = t * s) :
    typeIISharedExp (δ * (M * ((h : ℝ) / (q : ℝ)))) *
      (if mask m n then β m * star (γ n) * (q : ℂ)⁻¹ *
        (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n)) ((h : ℝ) / (q : ℝ)) else 0) =
      ∫ p : ℝ × ℝ, (∫ z in Ioc 0 U, ∫ v : ℝ,
        typeIISharedTranslatedMellinKernel rPhi (typeILogWindowSchwartz r hw hL hR)
          (typeILogWindowSchwartz r hw hL hR) δ M (M * t / C) ((m : ℝ) - n) h p z v *
            maskedMellinMatrix mask β γ p.1 p.2 m n) ∂(volume.prod volume) := by
  rw [masked_pairProductSchwartz_fourier_mellin rPhi r hM hw hL hR mask β γ q h m n hm hn,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [← mul_assoc, typeIIShared_common_profile_translated rPhi _ _ hδ hM hC hs ht hgap hU q hq h p,
      ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    dsimp only
    rw [← integral_mul_const]

end
end Erdos287.PairPrimeMoment
