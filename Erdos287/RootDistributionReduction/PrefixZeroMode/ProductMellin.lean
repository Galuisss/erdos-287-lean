import Erdos287.RootDistributionReduction.PrefixZeroMode.PairWindow
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Basic
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.PhaseAlgebra
import Erdos287.RootDistributionReduction.ModerateTypeI.LogProfile
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

def productWindowMellinKernel (g₁ g₂ : 𝓢(ℝ, ℂ)) (M m n s t : ℝ) : ℂ :=
  (𝓕 g₁) s * star ((𝓕 g₂) t) * physicalLogPhase (2 * Real.pi * (s - t)) M *
    physicalLogPhase (2 * Real.pi * s) m * star (physicalLogPhase (2 * Real.pi * t) n)

theorem productWindowMellinKernel_norm (g₁ g₂ : 𝓢(ℝ, ℂ)) (M m n s t : ℝ) :
    ‖productWindowMellinKernel g₁ g₂ M m n s t‖ = ‖(𝓕 g₁) s‖ * ‖(𝓕 g₂) t‖ := by
  simp only [productWindowMellinKernel, norm_mul, norm_star, physicalLogPhase_norm, mul_one]

theorem productWindowMellinKernel_integrable (g₁ g₂ : 𝓢(ℝ, ℂ)) (M m n : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M m n p.1 p.2)
      (volume.prod volume) := by
  have hg₁ : Integrable (fun s : ℝ ↦ ‖(𝓕 g₁) s‖) volume := (𝓕 g₁).integrable.norm
  have hg₂ : Integrable (fun t : ℝ ↦ ‖(𝓕 g₂) t‖) volume := (𝓕 g₂).integrable.norm
  apply (hg₁.mul_prod hg₂).mono'
  · apply Continuous.aestronglyMeasurable
    unfold productWindowMellinKernel physicalLogPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun p ↦ (productWindowMellinKernel_norm g₁ g₂ M m n p.1 p.2).le

theorem typeILogWindowSchwartz_phase_inversion (r : ℕ) {w L R u : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hu : 0 < u) :
    (typeILongCutoff r w L R u : ℂ) =
      ∫ t : ℝ, physicalLogPhase (2 * Real.pi * t) u *
        (𝓕 (typeILogWindowSchwartz r hw hL hR)) t := by
  rw [typeILogWindowSchwartz_mellin_inversion r hw hL hR hu]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    congr 1
    unfold physicalLogPhase
    congr 1
    push_cast
    ring

theorem integral_mul_star_integral (a b : ℝ → ℂ) :
    (∫ s : ℝ, a s) * star (∫ t : ℝ, b t) = ∫ s : ℝ, ∫ t : ℝ, a s * star (b t) := by
  simp only [integral_const_mul, integral_mul_const, Complex.star_def, integral_conj]

/-- The two original product windows separate into their own genuine Fourier densities.
The remaining long profile is exactly the twisted physical Phi. -/
theorem pairProductSchwartz_mellin (rPhi r : ℕ) {M w₁ L₁ R₁ w₂ L₂ R₂ : ℝ}
    (hM : 0 < M) (hw₁ : 0 < w₁) (hL₁ : 0 < L₁) (hR₁ : 0 < R₁)
    (hw₂ : 0 < w₂) (hL₂ : 0 < L₂) (hR₂ : 0 < R₂)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (u : ℝ) :
    pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u =
      ∫ s : ℝ, ∫ t : ℝ,
        productWindowMellinKernel (typeILogWindowSchwartz r hw₁ hL₁ hR₁)
          (typeILogWindowSchwartz r hw₂ hL₂ hR₂) M m n s t *
            twistedPhi rPhi (2 * Real.pi * (s - t)) (u / M) := by
  by_cases hu : 0 < u
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [pairProductSchwartz_apply]
    have he : (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) =
        star (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) := by simp
    rw [he, typeILogWindowSchwartz_phase_inversion r hw₁ hL₁ hR₁ (mul_pos hu hmR),
      typeILogWindowSchwartz_phase_inversion r hw₂ hL₂ hR₂ (mul_pos hu hnR)]
    rw [mul_assoc, integral_mul_star_integral, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s ↦ by
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        dsimp only
        rw [star_mul]
        have hp := physicalLogPhase_window_pair s t hM hu hmR hnR
        dsimp only [productWindowMellinKernel, twistedPhi]
        calc
          _ = ((𝓕 (typeILogWindowSchwartz r hw₁ hL₁ hR₁)) s *
              star ((𝓕 (typeILogWindowSchwartz r hw₂ hL₂ hR₂)) t)) *
                (physicalLogPhase (2 * Real.pi * s) (u * m) *
                  star (physicalLogPhase (2 * Real.pi * t) (u * n))) *
                    DICutoff.schwartzPhi rPhi (u / M) := by
            rw [DICutoff.schwartzPhi_apply]
            ring
          _ = _ := by rw [hp]; ring
  · have hphi : DICutoff.phi rPhi (u / M) = 0 :=
      DICutoff.phi_eq_zero_left (by exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hM.le).trans (by norm_num))
    simp only [pairProductSchwartz_apply, twistedPhi, DICutoff.schwartzPhi_apply, hphi,
      Complex.ofReal_zero, zero_mul, mul_zero, integral_zero]

end

end Erdos287.PairPrimeMoment
