import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.SourceMeasurable

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem twistedSchwartzPhi_fourier_joint_continuous (r : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ (𝓕 (twistedSchwartzPhi r p.1)) p.2) := by
  let F := fun (p : ℝ × ℝ) (x : ℝ) ↦
    Complex.exp (((-2 * Real.pi * x * p.2 : ℝ) : ℂ) * Complex.I) * twistedPhi r p.1 x
  have he (p : ℝ × ℝ) : (𝓕 (twistedSchwartzPhi r p.1)) p.2 = ∫ x : ℝ, F p x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    rfl
  rw [funext he]
  apply continuous_of_dominated (bound := fun x : ℝ ↦ ‖DICutoff.schwartzPhi r x‖)
  · intro p
    exact (((by fun_prop : Continuous (fun x : ℝ ↦
      Complex.exp (((-2 * Real.pi * x * p.2 : ℝ) : ℂ) * Complex.I)))).mul
        (twistedPhi_contDiff r p.1).continuous).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [F, twistedPhi]
      rw [norm_mul, norm_mul, physicalLogPhase_norm, mul_one, Complex.norm_exp]
      simp
  · exact (DICutoff.schwartzPhi r).integrable.norm
  · exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [F, twistedPhi, physicalLogPhase]
      fun_prop

theorem physicalPoissonPlaneDensity_joint_continuous (r : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × ℂ ↦
      physicalPoissonPlaneDensity r (twistedSchwartzPhi r p.1.1) p.1.2 p.2) := by
  let F := fun (p : (ℝ × ℝ) × ℂ) (z : ℂ) ↦
    Complex.exp (((-2 * Real.pi * inner ℝ z p.2 : ℝ) : ℂ) * Complex.I) *
      physicalPoissonPlaneProfile r (twistedSchwartzPhi r p.1.1) p.1.2 z
  let K : ℝ := ∫ x : ℝ, ‖DICutoff.schwartzPhi r x‖
  have hK : 0 ≤ K := integral_nonneg fun _ ↦ norm_nonneg _
  have he (p : (ℝ × ℝ) × ℂ) :
      physicalPoissonPlaneDensity r (twistedSchwartzPhi r p.1.1) p.1.2 p.2 = ∫ z : ℂ, F p z := by
    rw [physicalPoissonPlaneDensity, SchwartzMap.fourier_coe, Real.fourier_eq']
    rfl
  rw [funext he]
  apply continuous_of_dominated
    (bound := (Metric.closedBall (0 : ℂ) 6).indicator (fun _ ↦ K))
  · intro p
    exact (((by fun_prop : Continuous (fun z : ℂ ↦
      Complex.exp (((-2 * Real.pi * inner ℝ z p.2 : ℝ) : ℂ) * Complex.I)))).mul
        (physicalPoissonPlaneProfile_contDiff r (twistedSchwartzPhi r p.1.1) p.1.2).continuous).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun z ↦ by
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp]
      have hreal : (((( -2 * Real.pi * inner ℝ z p.2 : ℝ) : ℂ) * Complex.I)).re = 0 := by simp
      rw [hreal, Real.exp_zero, one_mul]
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 6
      · rw [indicator_of_mem hz]
        unfold physicalPoissonPlaneProfile
        rw [norm_mul, norm_mul]
        have h₁ : ‖DICutoff.schwartzPhi r (z.re + 2)‖ ≤ 1 := by
          rw [DICutoff.schwartzPhi_apply, Complex.norm_real,
            Real.norm_of_nonneg (DICutoff.phi_bounds r _).1]
          exact (DICutoff.phi_bounds r _).2
        have h₂ : ‖DICutoff.schwartzPhi r (z.im + 2)‖ ≤ 1 := by
          rw [DICutoff.schwartzPhi_apply, Complex.norm_real,
            Real.norm_of_nonneg (DICutoff.phi_bounds r _).1]
          exact (DICutoff.phi_bounds r _).2
        have hFT : ‖(𝓕 (twistedSchwartzPhi r p.1.1))
            (p.1.2 * Real.exp (z.re + z.im / 2))‖ ≤ K := by
          apply (Real.norm_fourier_le_integral_norm (twistedSchwartzPhi r p.1.1 : ℝ → ℂ) _).trans_eq
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [twistedSchwartzPhi_apply, norm_mul, physicalLogPhase_norm, mul_one]
        calc
          _ ≤ 1 * 1 * K := mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)) hFT
            (norm_nonneg _) (by norm_num)
          _ = K := by ring
      · rw [indicator_of_notMem hz]
        have hf : physicalPoissonPlaneProfile r (twistedSchwartzPhi r p.1.1) p.1.2 z = 0 := by
          by_contra hn
          exact hz (physicalPoissonPlaneProfile_support_ball r (twistedSchwartzPhi r p.1.1) p.1.2 hn)
        rw [hf, norm_zero]
  · exact (integrableOn_const (isCompact_closedBall (0 : ℂ) 6).measure_ne_top).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  · exact Filter.Eventually.of_forall fun z ↦ by
      dsimp only [F, physicalPoissonPlaneProfile]
      have hmap : Continuous (fun p : (ℝ × ℝ) × ℂ ↦
          (p.1.1, p.1.2 * Real.exp (z.re + z.im / 2))) := by fun_prop
      have hft := (twistedSchwartzPhi_fourier_joint_continuous r).comp hmap
      have hchar : Continuous (fun p : (ℝ × ℝ) × ℂ ↦
          Complex.exp (((-2 * Real.pi * inner ℝ z p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact hchar.mul ((continuous_const.mul continuous_const).mul hft)

theorem twistedPoissonMellinSource_physical_joint_continuous (r : ℕ) {Y : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) (x : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × ℂ ↦
      (twistedPoissonMellinSource r p.1.1 p.1.2 Y hY p.2).physical x) := by
  by_cases hx : 0 < x
  · have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
    simp_rw [twistedPoissonMellinSource_physical, BesselTransform.LogTest.mellinTwist_physical _ _ hY0 hx]
    have hphase : Continuous (fun p : (ℝ × ℝ) × ℂ ↦
        Complex.exp (-Complex.I * ((-2 * Real.pi * p.2.re : ℝ) : ℂ) * (Real.log (Y * x) : ℂ))) := by fun_prop
    exact (physicalPoissonPlaneDensity_joint_continuous r).mul (hphase.mul continuous_const)
  · simp only [BesselTransform.LogTest.physical, ite_eq_right hx]
    exact continuous_const

theorem twistedPoissonMellinSource_budget_joint_stronglyMeasurable (r : ℕ) {Y : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) :
    StronglyMeasurable (fun p : (ℝ × ℝ) × ℂ ↦ BesselTransform.derivativeBudget
      (twistedPoissonMellinSource r p.1.1 p.1.2 Y hY p.2)) := by
  simp_rw [twistedPoissonMellinSource, scaledSourceLogTest_derivativeBudget]
  exact (physicalPoissonPlaneDensity_joint_continuous r).norm.stronglyMeasurable.mul
    ((stronglyMeasurable_mellinTwist_budget (poissonBumpLogTest r Y hY)).comp_measurable measurable_snd)

end

end Erdos287.PairPrimeMoment
