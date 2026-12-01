import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Native
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.BoxEnvelope
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Mellin.Matrix
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.JointBudget
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.JointContinuity

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order fixedSourceConstant

def typeIISharedMellinKernel (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M a j h : ℝ) (p : ℝ × ℝ) (z v : ℝ) : ℂ :=
  productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
    typeIISharedDoubleKernel (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2))) a j h z v

theorem typeIIShared_common_profile_double_fourier (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M C s t j U : ℝ} (hM : 0 < M) (hC : 0 < C) (hs : 0 < s) (ht : t ≠ 0)
    (hj : j = t * s) (hU : 5 * M / (C * s) ≤ U) (q : ℕ) (hq : (q : ℝ) = C * s)
    (h : ℤ) (p : ℝ × ℝ) :
    commonProductMellinProfile r g₁ g₂ M q h p =
      ∫ z in Ioc 0 U, ∫ v : ℝ, typeIISharedMellinKernel r g₁ g₂ M (M * t / C) j h p z v := by
  have hqC : (q : ℂ) = ((C * s : ℝ) : ℂ) := by exact_mod_cast hq
  have hsource := typeIIShared_twisted_double_fourier r (2 * Real.pi * (p.1 - p.2))
    hM hC hs ht hj hU h
  have hnorm : (M : ℂ) * (q : ℂ)⁻¹ = ((M / (C * s) : ℝ) : ℂ) := by
    rw [hqC]
    push_cast
    ring
  have hfreq : M * ((h : ℝ) / (q : ℝ)) = M * (h : ℝ) / (C * s) := by rw [hq]; ring
  calc
    _ = productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        (((M / (C * s) : ℝ) : ℂ) *
          (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (M * h / (C * s))) := by
      unfold commonProductMellinProfile
      rw [hfreq, ← hnorm]
      ring
    _ = _ := by
      rw [hsource, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      dsimp only
      rw [← mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        simp only [typeIISharedMellinKernel, typeIISharedDoubleKernel]
        ring

theorem typeIISharedMellinKernel_box_envelope (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (j h z v : ℝ) (p : ℝ × ℝ) :
    ‖typeIISharedMellinKernel DICutoff.order g₁ g₂ M (M * t / C) j h p z v‖ ≤
      fixedSourceConstant ^ 2 * typeIFirstJointMellinWeight g₁ g₂ p.1 p.2 *
        typeIISharedBoxEnvelope 1 M T Cmin Cmax v := by
  rw [typeIISharedMellinKernel, norm_mul, productWindowMellinKernel_norm]
  have hh := typeIIShared_box_envelope
    (twistedSchwartzPhi DICutoff.order (2 * Real.pi * (p.1 - p.2)))
    (show 0 ≤ fixedSourceConstant ^ 2 * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (12 : ℕ) by positivity)
    hM hT hCmin hC hCC ht htt
    (typeIIShared_twisted_quadratic_decay (2 * Real.pi * (p.1 - p.2))) j h z v
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
  unfold typeIFirstJointMellinWeight typeIISharedBoxEnvelope typeIISharedProfileEnvelope
  ring

end
end Erdos287.PairPrimeMoment
