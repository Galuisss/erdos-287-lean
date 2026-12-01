import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.PlaneDerivatives
import Erdos287.RootDistributionReduction.PlaneEllipticBound
import Erdos287.RootDistributionReduction.FixedPoissonLogTest
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff LineDeriv

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem twistedPoissonPlane_global_controlMass_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ) :
    planeFourierControlMass (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) ≤ ((N ^ (35 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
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
      ‖planeFourierControl f z‖ ≤ 32 * ((N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
    norm_planeFourierControl_le f z (fun j hj ↦ twistedPoissonPlaneProfile_global_derivative_M26 hN τ
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) hj)
  change (∫ z : ℂ, ‖planeFourierControl f z‖) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _z in Metric.closedBall (0 : ℂ) 6, 32 * ((N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
      apply setIntegral_mono_on (planeFourierControl f).integrable.norm.integrableOn
        (integrableOn_const (isCompact_closedBall (0 : ℂ) 6).measure_ne_top)
        Metric.isClosed_closedBall.measurableSet hp
    _ = (36 * Real.pi) * (32 * ((N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2)) := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
        Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6),
        ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
      ring
    _ ≤ 4608 * ((N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
      have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (show 0 ≤ 1152 * ((N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) by positivity)
      nlinarith only [hh]
    _ ≤ N ^ DITail.omega * ((N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (4608 : ℝ) ≤ 10 ^ 256).trans
        (fixed_plane_derivative_constant_M26 hN)) (by positivity)
    _ = _ := by
      rw [show 35 * DITail.omega = DITail.omega + 34 * DITail.omega by ring, Real.rpow_add hN0]
      ring

theorem twistedPoissonPlane_global_weighted_l1_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ) :
    (∫ ξ : ℂ, (1 + |ξ.re|) ^ (6 : ℕ) * ‖physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a ξ‖) ≤
      ((N ^ (36 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (planeFourier_weighted_l1 (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a)).trans
  calc
    _ ≤ 128 * ((N ^ (35 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_left (twistedPoissonPlane_global_controlMass_M26 hN τ) (by norm_num)
    _ ≤ N ^ DITail.omega * ((N ^ (35 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (128 : ℝ) ≤ 10 ^ 256).trans
        (fixed_plane_derivative_constant_M26 hN)) (by positivity)
    _ = _ := by
      rw [show 36 * DITail.omega = DITail.omega + 35 * DITail.omega by ring, Real.rpow_add hN0]
      ring

/-- The complete actual Fourier coefficient mass pays every six-derivative
source modulation simultaneously. -/
theorem twistedPoissonPlane_global_source_budget_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ) :
    (∫ ξ : ℂ, N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a ξ‖) ≤ ((N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (twistedPoissonPlane_global_weighted_l1_M26 hN τ) (by positivity)).trans_eq
  rw [show 40 * DITail.omega = 4 * DITail.omega + 36 * DITail.omega by ring, Real.rpow_add hN0]
  ring

end

end Erdos287.PairPrimeMoment
