import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedPlaneBudget
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedBump
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Source

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem fixedSourceConstant_pow_fifteen : fixedSourceConstant ^ (15 : ℕ) ≤ Real.exp 1000000 := by
  have hlog : Real.log (10 : ℝ) ≤ 9 := by
    simpa only [show (10 : ℝ) - 1 = 9 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  rw [fixedSourceConstant, ← pow_mul, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 10) _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [hlog]

attribute [local irreducible] fixedSourceConstant DICutoff.order

theorem fixed_twistedPoissonPlane_source_pointwise (τ a : ℝ) (ξ : ℂ) :
    fixedSourceConstant ^ (4 : ℕ) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a ξ‖ ≤
        fixedSourceConstant ^ (14 : ℕ) * (1 + |τ|) ^ (12 : ℕ) /
          ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hp := planeFourier_weighted_pointwise
    (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) ξ
  have hm := fixed_twistedPoissonPlane_controlMass (a := a) τ
  have hc : (8 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
  calc
    _ ≤ fixedSourceConstant ^ (4 : ℕ) *
        (8 * planeFourierControlMass (physicalPoissonPlaneSchwartz DICutoff.order
          (twistedSchwartzPhi DICutoff.order τ) a) / ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
      simpa only [physicalPoissonPlaneDensity, mul_assoc] using
        mul_le_mul_of_nonneg_left hp (show 0 ≤ fixedSourceConstant ^ (4 : ℕ) by positivity)
    _ ≤ fixedSourceConstant ^ (4 : ℕ) *
        (8 * (fixedSourceConstant ^ (9 : ℕ) * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) /
          ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by gcongr
    _ = 8 * (fixedSourceConstant ^ (13 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ (13 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = _ := by ring

theorem twistedPoissonMellinSource_derivativeBudget_fixed (τ a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (twistedPoissonMellinSource DICutoff.order τ a Y hY ξ) ≤
      fixedSourceConstant ^ (14 : ℕ) * (1 + |τ|) ^ (12 : ℕ) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  rw [twistedPoissonMellinSource, scaledSourceLogTest_derivativeBudget]
  apply (mul_le_mul_of_nonneg_left (poissonBumpLogTest_mellin_budget_fixed hY ξ.re) (norm_nonneg _)).trans
  simpa only [mul_comm, mul_left_comm, mul_assoc] using fixed_twistedPoissonPlane_source_pointwise τ a ξ

theorem twistedPoissonMellinSource_exp_budget (τ a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (twistedPoissonMellinSource DICutoff.order τ a Y hY ξ) ≤
      Real.exp 1000000 * (1 + |τ|) ^ (12 : ℕ) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hC : fixedSourceConstant ^ (14 : ℕ) ≤ Real.exp 1000000 :=
    (pow_le_pow_right₀ fixedSourceConstant_one_le (by norm_num : (14 : ℕ) ≤ 15)).trans fixedSourceConstant_pow_fifteen
  exact (twistedPoissonMellinSource_derivativeBudget_fixed τ a hY ξ).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))

theorem twistedSchwartzPhi_zero (r : ℕ) : twistedSchwartzPhi r 0 = DICutoff.schwartzPhi r := by
  ext x
  simp only [twistedSchwartzPhi_apply, physicalLogPhase, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, mul_one]

theorem twistedPoissonMellinSource_zero (r : ℕ) (a Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    twistedPoissonMellinSource r 0 a Y hY ξ = poissonMellinSource r a Y hY ξ := by
  have hp : physicalPoissonPlaneSchwartz r (DICutoff.schwartzPhi r) a = poissonPlaneSchwartz r a := by
    ext z
    rfl
  unfold twistedPoissonMellinSource poissonMellinSource
  rw [twistedSchwartzPhi_zero]
  unfold physicalPoissonPlaneDensity poissonPlaneDensity
  rw [hp]

/-- Fixed source (6), with the exact original source object and no N-dependent loss. -/
theorem poissonMellinSource_exp_budget (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (poissonMellinSource DICutoff.order a Y hY ξ) ≤
      Real.exp 1000000 / ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have h := twistedPoissonMellinSource_exp_budget 0 a hY ξ
  rw [twistedPoissonMellinSource_zero] at h
  simpa only [abs_zero, add_zero, one_pow, mul_one] using h

end

end Erdos287.PairPrimeMoment
