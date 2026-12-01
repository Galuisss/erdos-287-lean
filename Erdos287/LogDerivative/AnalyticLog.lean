/-
Copyright the PrimeNumberTheoremAnd contributors.
Released under Apache 2.0 license; see LICENSE in this directory.
Adapted from AxiomMath/PrimeNumberTheoremAnd, commit
 d71f7b41560c1487cc6b9fbbe6914b55fd8aac13,
PrimeNumberTheoremAnd/StrongPNT.lean, LogOfAnalyticFunction.
Changes: arbitrary disk center, open-disk hypotheses, direct HasDerivAt interface;
removed the Architect annotations and PNT imports.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.Connected

open Filter Set Complex

namespace Erdos287.LogDerivative

/-- A normalized analytic logarithm on a zero-free open disk. -/
theorem exists_normalizedLog {R : ℝ} {c : ℂ} {B : ℂ → ℂ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ B (Metric.ball c R))
    (hnz : ∀ z ∈ Metric.ball c R, B z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball c R) ∧ J c = 0 ∧
      (∀ z ∈ Metric.ball c R, HasDerivAt J (deriv B z / B z) z) ∧
      (∀ z ∈ Metric.ball c R,
        Real.log ‖B z‖ - Real.log ‖B c‖ = (J z).re) := by
  obtain ⟨J_B, hJB⟩ : ∃ J_B : ℂ → ℂ, (∀ z ∈ Metric.ball c R, (HasDerivAt J_B (deriv B z / B z) z)) ∧ J_B c = 0 ∧ (∀ z ∈ Metric.ball c R, Real.log ‖B z‖ - Real.log ‖B c‖ = (J_B z).re) := by
    set f : ℂ → ℂ := fun z => deriv B z / B z;
    have hquot : AnalyticOnNhd ℂ f (Metric.ball c R) :=
      (hf.deriv).div
        (hf)
        hnz
    obtain ⟨J, hJ⟩ := DifferentiableOn.isExactOn_ball hquot.differentiableOn
    refine ⟨fun z ↦ J z - J c, fun z hz ↦ (hJ z hz).sub_const _, by simp, ?_⟩
    set H : ℂ → ℂ := fun z => Complex.exp (J z - J c) / B z
    have hJB_deriv : ∀ z ∈ Metric.ball c R, HasDerivAt (fun z ↦ J z - J c) (f z) z :=
      fun z hz ↦ (hJ z hz).sub_const _
    have hH_deriv : ∀ z ∈ Metric.ball c R, HasDerivAt H 0 z := by
      intro z hz
      have := (Complex.hasDerivAt_exp _).comp z (hJB_deriv z hz)
      convert! this.div (hf.differentiableOn.differentiableAt
        (Metric.isOpen_ball.mem_nhds hz) |>.hasDerivAt)
        (hnz z hz) using 1
      ring_nf!; grind
    have hH_const : ∀ z ∈ Metric.ball c R, H z = H c := by
      intro z hz
      have h_diffOn : DifferentiableOn ℂ H (Metric.ball c R) :=
        fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball c R) h_diffOn ?_ hz
        (Metric.mem_ball_self hR)
      intro x hx
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx,
        ← ContinuousLinearMap.toSpanSingleton_zero]
      exact (hH_deriv x hx).hasFDerivAt.fderiv
    have h_exp_re : ∀ z ∈ Metric.ball c R, Real.exp (J z - J c).re = ‖B z‖ / ‖B c‖ := by
      intro z hz
      have hc := hH_const z hz
      simp only [H, sub_self, Complex.exp_zero, one_div] at hc
      rw [div_eq_iff (hnz z hz), mul_comm] at hc
      rw [← Complex.norm_exp, ← norm_div, div_eq_mul_inv]
      exact enorm_eq_iff_norm_eq.mp (congrArg enorm hc)
    intro z hz
    have hBz := hnz z hz
    have hB0 := hnz c (Metric.mem_ball_self hR)
    rw [← Real.log_div (norm_ne_zero_iff.mpr hBz) (norm_ne_zero_iff.mpr hB0),
      ← h_exp_re z hz, Real.log_exp]
  refine ⟨J_B, ?_, hJB.2.1, hJB.1, hJB.2.2⟩
  intro z hz
  exact DifferentiableOn.analyticAt
    (fun w hw ↦ (hJB.1 w hw).differentiableAt.differentiableWithinAt)
    (Metric.isOpen_ball.mem_nhds hz)

end Erdos287.LogDerivative
