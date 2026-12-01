import Erdos287.RootDistributionReduction.PoissonRatioMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

/-- The two real coordinates are log(Yx) and log(U/V). -/
def physicalPoissonPlaneProfile (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) (z : ℂ) : ℂ :=
  DICutoff.schwartzPhi r (z.re + 2) * DICutoff.schwartzPhi r (z.im + 2) *
    𝓕 ψ (a * Real.exp (z.re + z.im / 2))

theorem physicalPoissonPlaneProfile_contDiff (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    ContDiff ℝ ∞ (physicalPoissonPlaneProfile r ψ a) := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  exact ((((DICutoff.schwartzPhi r).smooth ⊤).comp (hre.add contDiff_const)).mul
    (((DICutoff.schwartzPhi r).smooth ⊤).comp (him.add contDiff_const))).mul
      (((𝓕 ψ).smooth ⊤).comp
        (contDiff_const.mul (Real.contDiff_exp.comp (hre.add (him.div_const 2)))))

theorem physicalPoissonPlaneProfile_support_ball (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    Function.support (physicalPoissonPlaneProfile r ψ a) ⊆ Metric.closedBall (0 : ℂ) 6 := by
  intro z hz
  have h₁ : DICutoff.phi r (z.re + 2) ≠ 0 := by
    intro hzero
    exact hz (by simp only [physicalPoissonPlaneProfile, DICutoff.schwartzPhi_apply, hzero,
      Complex.ofReal_zero, zero_mul])
  have h₂ : DICutoff.phi r (z.im + 2) ≠ 0 := by
    intro hzero
    exact hz (by simp only [physicalPoissonPlaneProfile, DICutoff.schwartzPhi_apply, hzero,
      Complex.ofReal_zero, mul_zero, zero_mul])
  have hs₁ := DICutoff.support_phi_subset r h₁
  have hs₂ := DICutoff.support_phi_subset r h₂
  have hr : |z.re| ≤ 3 := abs_le.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hi : |z.im| ≤ 3 := abs_le.mpr ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hr, hi])

theorem physicalPoissonPlaneProfile_hasCompactSupport (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    HasCompactSupport (physicalPoissonPlaneProfile r ψ a) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 6)
    (physicalPoissonPlaneProfile_support_ball r ψ a)

def physicalPoissonPlaneSchwartz (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) : 𝓢(ℂ, ℂ) :=
  (physicalPoissonPlaneProfile_hasCompactSupport r ψ a).toSchwartzMap (physicalPoissonPlaneProfile_contDiff r ψ a)

@[simp] theorem physicalPoissonPlaneSchwartz_apply (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) (z : ℂ) :
    physicalPoissonPlaneSchwartz r ψ a z = physicalPoissonPlaneProfile r ψ a z := rfl

def physicalPoissonPlaneDensity (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) (ξ : ℂ) : ℂ := 𝓕 (physicalPoissonPlaneSchwartz r ψ a) ξ

theorem physicalPoissonPlaneDensity_integrable (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    Integrable (physicalPoissonPlaneDensity r ψ a) := (𝓕 (physicalPoissonPlaneSchwartz r ψ a)).integrable

theorem physicalPoissonPlaneDensity_mellin_integrable (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a X U V : ℝ) :
    Integrable (fun ξ : ℂ ↦ geometricMellinPhase ξ.re X * geometricMellinPhase ξ.im U *
      geometricMellinPhase (-ξ.im) V * physicalPoissonPlaneDensity r ψ a ξ) := by
  apply (physicalPoissonPlaneDensity_integrable r ψ a).norm.mono'
  · apply Continuous.aestronglyMeasurable
    have hp : Continuous (fun ξ : ℂ ↦ geometricMellinPhase ξ.re X * geometricMellinPhase ξ.im U *
        geometricMellinPhase (-ξ.im) V) := by unfold geometricMellinPhase; fun_prop
    exact hp.mul (𝓕 (physicalPoissonPlaneSchwartz r ψ a)).continuous
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      simp only [norm_mul, geometricMellinPhase_norm, one_mul, le_refl]

theorem physicalPoissonPlane_mellin_inverse (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) {X U V : ℝ}
    (hX : 1 ≤ X ∧ X ≤ Real.exp 2) (hU : U ∈ Icc (1 : ℝ) 2) (hV : V ∈ Icc (1 : ℝ) 2) :
    𝓕 ψ (a * X * Real.exp ((Real.log U - Real.log V) / 2)) =
      ∫ ξ : ℂ, geometricMellinPhase ξ.re X * geometricMellinPhase ξ.im U *
        geometricMellinPhase (-ξ.im) V * physicalPoissonPlaneDensity r ψ a ξ := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX.1
  have hU0 : 0 < U := lt_of_lt_of_le (by norm_num) hU.1
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV.1
  have hlogX : 0 ≤ Real.log X ∧ Real.log X ≤ 2 := by
    refine ⟨Real.log_nonneg hX.1, ?_⟩
    have hl := Real.log_le_log hX0 hX.2
    rwa [Real.log_exp] at hl
  have hlogU : 0 ≤ Real.log U ∧ Real.log U ≤ 1 :=
    ⟨Real.log_nonneg hU.1, (Real.log_le_log hU0 hU.2).trans
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩
  have hlogV : 0 ≤ Real.log V ∧ Real.log V ≤ 1 :=
    ⟨Real.log_nonneg hV.1, (Real.log_le_log hV0 hV.2).trans
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩
  let z := Complex.mk (Real.log X) (Real.log U - Real.log V)
  have hb₁ : DICutoff.phi r (z.re + 2) = 1 :=
    DICutoff.phi_eq_one ⟨by dsimp only [z]; linarith [hlogX.1], by dsimp only [z]; linarith [hlogX.2]⟩
  have hb₂ : DICutoff.phi r (z.im + 2) = 1 :=
    DICutoff.phi_eq_one ⟨by dsimp only [z]; linarith [hlogU.1, hlogV.2], by dsimp only [z]; linarith [hlogU.2, hlogV.1]⟩
  have hinv := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℂ, ℂ)) (physicalPoissonPlaneSchwartz r ψ a)) z
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv
  have hphase (ξ : ℂ) : Complex.exp (((2 * Real.pi * inner ℝ ξ z : ℝ) : ℂ) * Complex.I) =
      geometricMellinPhase ξ.re X * geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V := by
    rw [mul_assoc (geometricMellinPhase ξ.re X) (geometricMellinPhase ξ.im U)
      (geometricMellinPhase (-ξ.im) V), geometricMellinPhase_mul_neg,
      geometricMellinPhase, ← Complex.exp_add]
    congr 1
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, z]
    push_cast
    ring
  simp_rw [hphase, smul_eq_mul] at hinv
  rw [physicalPoissonPlaneSchwartz_apply, physicalPoissonPlaneProfile, DICutoff.schwartzPhi_apply,
    DICutoff.schwartzPhi_apply, hb₁, hb₂, Complex.ofReal_one, one_mul] at hinv
  have he : a * Real.exp (z.re + z.im / 2) = a * X * Real.exp ((Real.log U - Real.log V) / 2) := by
    dsimp only [z]
    rw [Real.exp_add, Real.exp_log hX0]
    ring
  rw [he] at hinv
  simpa only [one_mul, physicalPoissonPlaneDensity] using hinv.symm

end

end Erdos287.PairPrimeMoment
