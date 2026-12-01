import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedPlaneDerivatives
import Erdos287.RootDistributionReduction.PlaneEllipticBound
import Erdos287.RootDistributionReduction.FixedPoissonLogTest
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff LineDeriv

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem fixed_twistedPoissonPlane_controlMass {a : ℝ} (τ : ℝ) :
    planeFourierControlMass (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) ≤ ((fixedSourceConstant ^ (9 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  let f := physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a
  have hs : tsupport (f : ℂ → ℂ) ⊆ Metric.closedBall (0 : ℂ) 6 :=
    closure_minimal (physicalPoissonPlaneProfile_support_ball DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) Metric.isClosed_closedBall
  have hc : tsupport (planeFourierControl f : ℂ → ℂ) ⊆ Metric.closedBall (0 : ℂ) 6 :=
    (tsupport_planeFourierControl_subset f).trans hs
  have hz (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) 6) : ‖planeFourierControl f z‖ = 0 := by
    have hh : planeFourierControl f z = 0 := by
      by_contra hn
      exact hz (hc (subset_tsupport _ hn))
    rw [hh, norm_zero]
  have hp (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 6) :
      ‖planeFourierControl f z‖ ≤ 32 * ((fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
    norm_planeFourierControl_le f z (fun j hj ↦ fixed_twistedPoissonPlane_derivative τ
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) hj)
  change (∫ z : ℂ, ‖planeFourierControl f z‖) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _z in Metric.closedBall (0 : ℂ) 6, 32 * ((fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
      apply setIntegral_mono_on (planeFourierControl f).integrable.norm.integrableOn
        (integrableOn_const (isCompact_closedBall (0 : ℂ) 6).measure_ne_top)
        Metric.isClosed_closedBall.measurableSet hp
    _ = (36 * Real.pi) * (32 * ((fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2)) := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
        Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6),
        ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
      ring
    _ ≤ 4608 * ((fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
      have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (show 0 ≤ 1152 * ((fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) by positivity [fixedSourceConstant_one_le])
      nlinarith only [hh]
    _ ≤ fixedSourceConstant * ((fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (4608 : ℝ) ≤ 10 ^ 256).trans
        ((show (10 : ℝ) ^ (256 : ℕ) ≤ fixedSourceConstant by rfl))) (by positivity [fixedSourceConstant_one_le])
    _ = _ := by
      ring

theorem fixed_twistedPoissonPlane_weighted_l1 {a : ℝ} (τ : ℝ) :
    (∫ ξ : ℂ, (1 + |ξ.re|) ^ (6 : ℕ) * ‖physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a ξ‖) ≤
      ((fixedSourceConstant ^ (10 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  apply (planeFourier_weighted_l1 (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a)).trans
  calc
    _ ≤ 128 * ((fixedSourceConstant ^ (9 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_left (fixed_twistedPoissonPlane_controlMass τ) (by norm_num)
    _ ≤ fixedSourceConstant * ((fixedSourceConstant ^ (9 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (128 : ℝ) ≤ 10 ^ 256).trans
        ((show (10 : ℝ) ^ (256 : ℕ) ≤ fixedSourceConstant by rfl))) (by positivity [fixedSourceConstant_one_le])
    _ = _ := by
      ring

/-- The complete actual Fourier coefficient mass pays every six-derivative
source modulation simultaneously. -/
theorem fixed_twistedPoissonPlane_source_budget {a : ℝ} (τ : ℝ) :
    (∫ ξ : ℂ, fixedSourceConstant ^ (4 : ℕ) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a ξ‖) ≤ ((fixedSourceConstant ^ (14 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (fixed_twistedPoissonPlane_weighted_l1 τ) (by positivity [fixedSourceConstant_one_le])).trans_eq
  ring

end

end Erdos287.PairPrimeMoment
