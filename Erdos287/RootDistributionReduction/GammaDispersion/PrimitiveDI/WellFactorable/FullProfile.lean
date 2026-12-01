import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullClassPhase
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.TranslatedMellin
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.TranslationBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

theorem sharedWF_small_exp_translation (J q d m : ℕ) (a h : ℤ) {M : ℝ}
    (hJ : 0 < J) (hq : 0 < q) (hm : 0 < m) (hM : 0 < M) (hd : d = J * q) :
    Complex.exp (2 * Real.pi * Complex.I * ((h * a : ℤ) : ℂ) / (((d * m : ℕ) : ℂ))) =
      typeIISharedExp (((a : ℝ) / ((J : ℝ) * M * m)) * (M * ((h : ℝ) / q))) := by
  rw [typeIIShared_small_phase_argument (by exact_mod_cast hJ) hM (by exact_mod_cast hm) (by exact_mod_cast hq)]
  unfold typeIISharedExp
  rw [hd]
  push_cast
  congr 1
  ring

theorem sharedWF_pairProduct_full_profile (Δ q₁ q₂ r₁ r₂ s m n J q t : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m]
    (hJ : 0 < J) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    (hperiod : Δ * (q₁ * r₁) * (q₂ * r₂) * s = J * q)
    (a b₁ b₂ m₀ h : ℤ) (rPhi r : ℕ) {M w L R C U : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hC : 0 < C)
    (hδ : |(a : ℝ) / ((J : ℝ) * M * m)| ≤ 1 / 4)
    (hU : 6 * M / (C * s) ≤ U) (hqs : (q : ℝ) = C * s)
    (hn : 0 < n) (hgap : (m : ℝ) - n = (t : ℝ) * s) (β γ : ℕ → ℂ) :
    β m * star (γ n) * (q : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n)) ((h : ℝ) / q) *
        sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s m n a b₁ b₂ m₀ t h =
      ∫ p : ℝ × ℝ, (∫ z in Ioc 0 U, ∫ v : ℝ,
        (typeIISharedTranslatedMellinKernel rPhi (typeILogWindowSchwartz r hw hL hR)
          (typeILogWindowSchwartz r hw hL hR) ((a : ℝ) / ((J : ℝ) * M * m)) M (M * t / C)
          ((m : ℝ) - n) h p z v * maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 m n) *
          Kloosterman.reciprocalPhase ((q₂ * r₂) * m) (h * a * t)
            (((Δ * (q₁ * r₁) * n : ℕ) : ZMod ((q₂ * r₂) * m))) *
          sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ m a b₁ b₂ m₀ h s n) ∂(volume.prod volume) := by
  have he := typeIIShared_pairProduct_translated rPhi r hδ hM hw hL hR hC
    (by exact_mod_cast hs) (by exact_mod_cast ht.ne') hU (fun _ _ ↦ True) β γ q hqs h m n
    (NeZero.pos m) hn hgap
  simp only [ite_true] at he
  have hphase := sharedWF_small_exp_translation J q (Δ * (q₁ * r₁) * (q₂ * r₂) * s)
    m a h hJ hq (NeZero.pos m) hM hperiod
  unfold sharedWFFullExpression
  rw [hphase]
  calc
    _ = (typeIISharedExp (((a : ℝ) / ((J : ℝ) * M * m)) * (M * ((h : ℝ) / q))) *
        (β m * star (γ n) * (q : ℂ)⁻¹ *
          (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n)) ((h : ℝ) / q))) *
        (Kloosterman.reciprocalPhase ((q₂ * r₂) * m) (h * a * t)
          (((Δ * (q₁ * r₁) * n : ℕ) : ZMod ((q₂ * r₂) * m))) *
          sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ m a b₁ b₂ m₀ h s n) := by ring
    _ = _ := by
      rw [he, ← integral_mul_const]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [← integral_mul_const]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        dsimp only
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v ↦ by ring

end

end Erdos287.PairPrimeMoment
