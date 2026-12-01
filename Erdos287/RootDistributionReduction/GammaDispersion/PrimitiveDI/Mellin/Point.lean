import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Mellin.Matrix

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped Classical SchwartzMap FourierTransform

theorem masked_pairProductSchwartz_fourier_mellin (rPhi r : ℕ) {M w L R : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (q : ℕ) (h : ℤ)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (if mask m n then β m * star (γ n) * (q : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n)) ((h : ℝ) / (q : ℝ)) else 0) =
      ∫ p : ℝ × ℝ, commonProductMellinProfile rPhi
        (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR) M q h p *
          maskedMellinMatrix mask β γ p.1 p.2 m n ∂(volume.prod volume) := by
  let g := typeILogWindowSchwartz r hw hL hR
  by_cases hp : mask m n
  · rw [if_pos hp, pairProductSchwartz_fourier_mellin rPhi r hM hw hL hR hw hL hR m n hm hn]
    rw [← integral_prod _ (productWindowMellinFourier_integrable rPhi g g hM m n _), ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p ↦ by
      simp only [commonProductMellinProfile, maskedMellinMatrix, if_pos hp,
        productWindowMellinKernel_pair_split g g M m n p.1 p.2,
        mellinTwistedCoefficient, star_mul]
      ring
  · simp only [if_neg hp, maskedMellinMatrix, mul_zero, integral_zero]

theorem maskedProductMellin_integrable (rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ}
    (hM : 0 < M) (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (q : ℕ) (h : ℤ) (m n : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ commonProductMellinProfile rPhi g₁ g₂ M q h p *
      maskedMellinMatrix mask β γ p.1 p.2 m n) (volume.prod volume) := by
  by_cases hp : mask m n
  · apply ((productWindowMellinFourier_integrable rPhi g₁ g₂ hM m n ((h : ℝ) / (q : ℝ))).const_mul
      (β m * star (γ n) * (q : ℂ)⁻¹)).congr
    exact Filter.Eventually.of_forall fun p ↦ by
      simp only [commonProductMellinProfile, maskedMellinMatrix, if_pos hp,
        productWindowMellinKernel_pair_split g₁ g₂ M m n p.1 p.2, mellinTwistedCoefficient, star_mul]
      ring
  · apply (integrable_zero (ℝ × ℝ) ℂ (volume.prod volume)).congr
    exact Filter.Eventually.of_forall fun p ↦ by simp only [maskedMellinMatrix, if_neg hp, mul_zero, Pi.zero_apply]

end

end Erdos287.PairPrimeMoment
