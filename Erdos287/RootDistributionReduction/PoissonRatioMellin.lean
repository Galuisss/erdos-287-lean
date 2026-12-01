import Erdos287.RootDistributionReduction.GeometricLogBudget
import Mathlib.Analysis.Fourier.Inversion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def poissonRatioProfile (r : ℕ) (a x v : ℝ) : ℂ :=
  DICutoff.schwartzPhi r (v + 2) * 𝓕 (DICutoff.schwartzPhi r) (a * Real.exp (v / 2) * x)

theorem poissonRatioProfile_contDiff (r : ℕ) (a x : ℝ) :
    ContDiff ℝ ∞ (poissonRatioProfile r a x) := by
  have hb : ContDiff ℝ ∞ (fun v : ℝ ↦ DICutoff.schwartzPhi r (v + 2)) :=
    ((DICutoff.schwartzPhi r).smooth ⊤).comp (contDiff_id.add contDiff_const)
  have he : ContDiff ℝ ∞ (fun v : ℝ ↦ a * Real.exp (v / 2) * x) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul contDiff_const
  exact hb.mul (((𝓕 (DICutoff.schwartzPhi r)).smooth ⊤).comp he)

theorem poissonRatioProfile_hasCompactSupport (r : ℕ) (a x : ℝ) :
    HasCompactSupport (poissonRatioProfile r a x) := by
  have hs : HasCompactSupport (fun v : ℝ ↦ DICutoff.schwartzPhi r (v + 2)) :=
    ((DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero).comp_homeomorph
      (Homeomorph.addRight (2 : ℝ))
  exact hs.mul_right

def poissonRatioSchwartz (r : ℕ) (a x : ℝ) : 𝓢(ℝ, ℂ) :=
  (poissonRatioProfile_hasCompactSupport r a x).toSchwartzMap (poissonRatioProfile_contDiff r a x)

@[simp] theorem poissonRatioSchwartz_apply (r : ℕ) (a x v : ℝ) :
    poissonRatioSchwartz r a x v = poissonRatioProfile r a x v := rfl

def poissonRatioDensity (r : ℕ) (a x ξ : ℝ) : ℂ := 𝓕 (poissonRatioSchwartz r a x) ξ

def geometricMellinPhase (ξ U : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ * Real.log U : ℝ) : ℂ) * Complex.I)

theorem geometricMellinPhase_norm (ξ U : ℝ) : ‖geometricMellinPhase ξ U‖ = 1 := by
  simp only [geometricMellinPhase, Complex.norm_exp]
  simp

theorem geometricMellinPhase_mul_neg (ξ U V : ℝ) :
    geometricMellinPhase ξ U * geometricMellinPhase (-ξ) V =
      Complex.exp (((2 * Real.pi * ξ * (Real.log U - Real.log V) : ℝ) : ℂ) * Complex.I) := by
  rw [geometricMellinPhase, geometricMellinPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem poissonRatioDensity_integrable (r : ℕ) (a x : ℝ) :
    Integrable (poissonRatioDensity r a x) := (𝓕 (poissonRatioSchwartz r a x)).integrable

theorem poissonRatioDensity_mellin_integrable (r : ℕ) (a x U V : ℝ) :
    Integrable (fun ξ ↦ geometricMellinPhase ξ U * geometricMellinPhase (-ξ) V *
      poissonRatioDensity r a x ξ) := by
  apply (poissonRatioDensity_integrable r a x).norm.mono'
  · apply Continuous.aestronglyMeasurable
    unfold geometricMellinPhase poissonRatioDensity
    exact (by fun_prop : Continuous (fun ξ : ℝ ↦
      Complex.exp (((2 * Real.pi * ξ * Real.log U : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * (-ξ) * Real.log V : ℝ) : ℂ) * Complex.I))).mul
      (𝓕 (poissonRatioSchwartz r a x)).continuous
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_mul, geometricMellinPhase_norm, geometricMellinPhase_norm, one_mul, one_mul]

/-- Exact Mellin separation of the two positive frequency columns on a
genuine rectangular dyadic block. -/
theorem poissonRatio_mellin_inverse (r : ℕ) (a x : ℝ) {U V : ℝ}
    (hU : U ∈ Icc (1 : ℝ) 2) (hV : V ∈ Icc (1 : ℝ) 2) :
    𝓕 (DICutoff.schwartzPhi r) (a * Real.exp ((Real.log U - Real.log V) / 2) * x) =
      ∫ ξ : ℝ, geometricMellinPhase ξ U * geometricMellinPhase (-ξ) V *
        poissonRatioDensity r a x ξ := by
  let t := Real.log U - Real.log V
  have hU0 : 0 < U := lt_of_lt_of_le (by norm_num) hU.1
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV.1
  have hlogU : 0 ≤ Real.log U ∧ Real.log U ≤ 1 :=
    ⟨Real.log_nonneg hU.1, (Real.log_le_log hU0 hU.2).trans
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩
  have hlogV : 0 ≤ Real.log V ∧ Real.log V ≤ 1 :=
    ⟨Real.log_nonneg hV.1, (Real.log_le_log hV0 hV.2).trans
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩
  have hb : DICutoff.phi r (t + 2) = 1 := DICutoff.phi_eq_one
    ⟨by dsimp only [t]; linarith [hlogU.1, hlogV.2], by dsimp only [t]; linarith [hlogU.2, hlogV.1]⟩
  have hinv := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) (poissonRatioSchwartz r a x)) t
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv
  have hi : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) *
      poissonRatioDensity r a x ξ) = poissonRatioProfile r a x t := by
    simpa only [poissonRatioDensity, poissonRatioSchwartz_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      mul_assoc, mul_comm, mul_left_comm] using hinv
  rw [poissonRatioProfile, DICutoff.schwartzPhi_apply, hb, Complex.ofReal_one, one_mul] at hi
  simp_rw [geometricMellinPhase_mul_neg]
  exact hi.symm

end

end Erdos287.PairPrimeMoment
