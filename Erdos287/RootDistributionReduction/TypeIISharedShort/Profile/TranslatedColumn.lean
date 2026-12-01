import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.TranslatedMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical SchwartzMap FourierTransform

def typeIISharedTranslatedOuterAmplitude (g₁ g₂ : 𝓢(ℝ, ℂ)) (δ M T Cmin Cmax C t : ℝ)
    (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) : ℂ :=
  typeIISharedOuterAmplitude g₁ g₂ M T Cmin Cmax C t m p z v *
    typeIISharedExp (δ * (M * t / C * v))

theorem typeIISharedTranslatedOuterAmplitude_norm (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (δ : ℝ) (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    ‖typeIISharedTranslatedOuterAmplitude g₁ g₂ δ M T Cmin Cmax C t m p z v‖ ≤ 1 := by
  rw [typeIISharedTranslatedOuterAmplitude, norm_mul, typeIISharedExp_norm, mul_one]
  exact typeIISharedOuterAmplitude_norm g₁ g₂ hM hT hCmin hC hCC ht htt m p z v

theorem typeIIShared_translated_kernel_eq_weight_column (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (δ : ℝ) (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (m n h : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    typeIISharedTranslatedMellinKernel DICutoff.order g₁ g₂ δ M (M * t / C) ((m : ℝ) - n) h p z v *
        maskedMellinMatrix mask β γ p.1 p.2 m n =
      if mask m n then (typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax p v : ℂ) *
        typeIISharedTranslatedOuterAmplitude g₁ g₂ δ M T Cmin Cmax C t m p z v *
        mellinTwistedCoefficient p.1 β m *
          sharedShortFourierColumn (fun k => star (γ k)) (-2 * Real.pi * p.2) z (z * v) n h else 0 := by
  have he := typeIIShared_kernel_eq_outer_column DICutoff.order g₁ g₂ M (M * t / C) mask β γ m n h p z v
  have hf := typeIISharedOuterProfile_factor g₁ g₂ hM hT hCmin hC hCC ht htt m p z v
  calc
    _ = (typeIISharedMellinKernel DICutoff.order g₁ g₂ M (M * t / C) ((m : ℝ) - n) h p z v *
        maskedMellinMatrix mask β γ p.1 p.2 m n) * typeIISharedExp (δ * (M * t / C * v)) := by
      unfold typeIISharedTranslatedMellinKernel
      ring
    _ = _ := by
      rw [he]
      split_ifs with hp
      · rw [hf]
        unfold typeIISharedTranslatedOuterAmplitude
        ring
      · exact zero_mul _

end
end Erdos287.PairPrimeMoment
