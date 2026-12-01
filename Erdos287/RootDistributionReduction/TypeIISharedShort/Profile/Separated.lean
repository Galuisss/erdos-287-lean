import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Integrability
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Mellin.Point

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

theorem typeIIShared_pairProduct_double_fourier (rPhi r : ℕ) {M w L R C s t U : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hC : 0 < C) (hs : 0 < s) (ht : t ≠ 0) (hU : 5 * M / (C * s) ≤ U)
    (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (q : ℕ) (hq : (q : ℝ) = C * s)
    (h : ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hgap : (m : ℝ) - n = t * s) :
    (if mask m n then β m * star (γ n) * (q : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n)) ((h : ℝ) / (q : ℝ)) else 0) =
      ∫ p : ℝ × ℝ, (∫ z in Ioc 0 U, ∫ v : ℝ,
        typeIISharedMellinKernel rPhi (typeILogWindowSchwartz r hw hL hR)
          (typeILogWindowSchwartz r hw hL hR) M (M * t / C) ((m : ℝ) - n) h p z v *
            maskedMellinMatrix mask β γ p.1 p.2 m n) ∂(volume.prod volume) := by
  rw [masked_pairProductSchwartz_fourier_mellin rPhi r hM hw hL hR mask β γ q h m n hm hn]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [typeIIShared_common_profile_double_fourier rPhi _ _ hM hC hs ht hgap hU q hq h p,
      ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    dsimp only
    rw [← integral_mul_const]

theorem typeIIShared_masked_kernel_integrable (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (m n : ℕ) (j h U : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      typeIISharedMellinKernel DICutoff.order g₁ g₂ M (M * t / C) j h q.1 q.2.1 q.2.2 *
        maskedMellinMatrix mask β γ q.1.1 q.1.2 m n)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hmat : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => maskedMellinMatrix mask β γ q.1.1 q.1.2 m n) := by
    unfold maskedMellinMatrix
    split_ifs
    · unfold mellinTwistedCoefficient physicalLogPhase
      fun_prop
    · exact continuous_const
  have hmatNorm (p : ℝ × ℝ) : ‖maskedMellinMatrix mask β γ p.1 p.2 m n‖ ≤ ‖β m‖ * ‖γ n‖ := by
    unfold maskedMellinMatrix
    split_ifs
    · simp only [norm_mul, norm_star, mellinTwistedCoefficient_norm, le_refl]
    · simp only [norm_zero]
      positivity
  have hK := typeIISharedMellinKernel_joint_integrable g₁ g₂ hM hT hCmin hC hCC ht htt j h U
  apply (hK.norm.mul_const (‖β m‖ * ‖γ n‖)).mono'
    ((typeIISharedMellinKernel_joint_continuous DICutoff.order g₁ g₂ M (M * t / C) j h).mul hmat).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmatNorm q.1) (norm_nonneg _)

end
end Erdos287.PairPrimeMoment
