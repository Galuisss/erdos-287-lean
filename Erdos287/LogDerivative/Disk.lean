/-
Released under Apache 2.0 license; see LICENSE in this directory.
The disk estimates combine mathlib's Borel–Carathéodory and Cauchy theorems
with the analytic logarithm adapted from PrimeNumberTheoremAnd.
-/
import Erdos287.LogDerivative.AnalyticLog
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville

open Metric Set Complex

namespace Erdos287.LogDerivative

/-- Borel–Carathéodory on a smaller closed disk about an arbitrary center. -/
theorem norm_le_of_re_le {M r R : ℝ} {c z : ℂ} {g : ℂ → ℂ}
    (hM : 0 < M) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (ball c R)) (hgc : g c = 0)
    (hre : ∀ w ∈ ball c R, (g w).re ≤ M) (hz : z ∈ closedBall c r) :
    ‖g z‖ ≤ 2 * M * r / (R - r) := by
  have hzr : ‖z - c‖ ≤ r := mem_closedBall_iff_norm.mp hz
  have hR : 0 < R := lt_of_le_of_lt ((norm_nonneg _).trans hzr) hrR
  have hdiff : DifferentiableOn ℂ (fun w ↦ g (w + c)) (ball 0 R) := by
    intro w hw
    have hwc : w + c ∈ ball c R := by simpa [dist_eq_norm] using hw
    exact ((hg (w + c) hwc).differentiableAt.comp w
      (differentiableAt_id.add_const c)).differentiableWithinAt
  have hpoint := Complex.borelCaratheodory_zero hM hdiff
    (fun w hw ↦ hre (w + c) (by simpa [dist_eq_norm] using hw)) hR
    (show z - c ∈ ball 0 R by simpa [dist_eq_norm] using hzr.trans_lt hrR)
    (by simpa using hgc)
  simp only [sub_add_cancel] at hpoint
  refine hpoint.trans ?_
  gcongr
  · exact mul_nonneg (mul_nonneg (by norm_num) hM.le)
      ((norm_nonneg _).trans hzr)

/-- Cauchy's estimate after Borel–Carathéodory, with an independent intermediate radius. -/
theorem norm_deriv_le_of_re_le {M r s R : ℝ} {c z : ℂ} {g : ℂ → ℂ}
    (hM : 0 < M) (hrs : r < s) (hsR : s < R)
    (hg : AnalyticOnNhd ℂ g (ball c R)) (hgc : g c = 0)
    (hre : ∀ w ∈ ball c R, (g w).re ≤ M) (hz : z ∈ closedBall c r) :
    ‖deriv g z‖ ≤ (2 * M * s / (R - s)) / (s - r) := by
  have hsub : closedBall z (s - r) ⊆ ball c R := by
    intro w hw
    apply mem_ball.mpr
    have hwz := mem_closedBall.mp hw
    have hzc := mem_closedBall.mp hz
    exact lt_of_le_of_lt ((dist_triangle w z c).trans (by linarith)) hsR
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hrs)
    (hg.differentiableOn.diffContOnCl_ball hsub)
  intro w hw
  apply norm_le_of_re_le hM hsR hg hgc hre
  apply mem_closedBall.mpr
  have hwz := (mem_sphere.mp hw)
  have hzc := mem_closedBall.mp hz
  exact (dist_triangle w z c).trans (by linarith)

/-- Explicit zero-free logarithmic-derivative bound from a real-part logarithm bound. -/
theorem norm_logDeriv_le {M r s R : ℝ} {c z : ℂ} {f : ℂ → ℂ}
    (hM : 0 < M) (hrs : r < s) (hsR : s < R)
    (hf : AnalyticOnNhd ℂ f (ball c R))
    (hnz : ∀ w ∈ ball c R, f w ≠ 0)
    (hbound : ∀ w ∈ ball c R, Real.log ‖f w‖ - Real.log ‖f c‖ ≤ M)
    (hz : z ∈ closedBall c r) :
    ‖deriv f z / f z‖ ≤ (2 * M * s / (R - s)) / (s - r) := by
  have hR : 0 < R :=
    lt_of_le_of_lt (dist_nonneg.trans (mem_closedBall.mp hz)) (hrs.trans hsR)
  obtain ⟨J, hJ, hJc, hdJ, hreJ⟩ := exists_normalizedLog hR hf hnz
  have hzR := closedBall_subset_ball (hrs.trans hsR) hz
  rw [← (hdJ z hzR).deriv]
  apply norm_deriv_le_of_re_le hM hrs hsR hJ hJc _ hz
  intro w hw
  rw [← hreJ w hw]
  exact hbound w hw

/-- A center lower bound and a disk upper bound supply the logarithm bound. -/
theorem log_norm_sub_le_log_div {a b : ℝ} {u v : ℂ}
    (ha : 0 < a) (hu : a ≤ ‖u‖) (hv : ‖v‖ ≤ b) (hv0 : v ≠ 0) :
    Real.log ‖v‖ - Real.log ‖u‖ ≤ Real.log (b / a) := by
  have hvpos := norm_pos_iff.mpr hv0
  have hb : 0 < b := hvpos.trans_le hv
  rw [Real.log_div hb.ne' ha.ne']
  exact sub_le_sub (Real.log_le_log hvpos hv) (Real.log_le_log ha hu)

/-- An inverse-function estimate on the smaller zero-free disk. -/
theorem norm_inv_le {M r R : ℝ} {c z : ℂ} {f : ℂ → ℂ}
    (hM : 0 < M) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (ball c R))
    (hnz : ∀ w ∈ ball c R, f w ≠ 0)
    (hbound : ∀ w ∈ ball c R, Real.log ‖f w‖ - Real.log ‖f c‖ ≤ M)
    (hz : z ∈ closedBall c r) :
    ‖(f z)⁻¹‖ ≤ Real.exp (2 * M * r / (R - r)) / ‖f c‖ := by
  have hR : 0 < R :=
    lt_of_le_of_lt (dist_nonneg.trans (mem_closedBall.mp hz)) hrR
  obtain ⟨J, hJ, hJc, hdJ, hreJ⟩ := exists_normalizedLog hR hf hnz
  have hzR := closedBall_subset_ball hrR hz
  have hJz := norm_le_of_re_le hM hrR hJ hJc
    (fun w hw ↦ by rw [← hreJ w hw]; exact hbound w hw) hz
  have hlog : -Real.log ‖f z‖ ≤
      2 * M * r / (R - r) - Real.log ‖f c‖ := by
    have hre := (neg_le_abs (J z).re).trans (Complex.abs_re_le_norm (J z))
    rw [← hreJ z hzR] at hre
    linarith
  have hfc := norm_pos_iff.mpr (hnz c (mem_ball_self hR))
  have hfz := norm_pos_iff.mpr (hnz z hzR)
  calc ‖(f z)⁻¹‖ = Real.exp (-Real.log ‖f z‖) := by
          rw [norm_inv, Real.exp_neg, Real.exp_log hfz]
       _ ≤ Real.exp (2 * M * r / (R - r) - Real.log ‖f c‖) :=
          Real.exp_le_exp.mpr hlog
       _ = Real.exp (2 * M * r / (R - r)) / ‖f c‖ := by
          rw [Real.exp_sub, Real.exp_log hfc]

/-- The radii used by the small-conductor estimates yield the constant `140`. -/
theorem exists_normalizedLog_le_140 {M : ℝ} {c : ℂ} {f : ℂ → ℂ}
    (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (ball c (71 / 64)))
    (hnz : ∀ w ∈ ball c (71 / 64), f w ≠ 0)
    (hbound : ∀ w ∈ ball c (71 / 64), Real.log ‖f w‖ - Real.log ‖f c‖ ≤ M) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (ball c (71 / 64)) ∧ J c = 0 ∧
      (∀ w ∈ ball c (71 / 64), HasDerivAt J (deriv f w / f w) w) ∧
      (∀ w ∈ ball c (71 / 64), Real.log ‖f w‖ - Real.log ‖f c‖ = (J w).re) ∧
      (∀ w ∈ closedBall c (35 / 32), ‖J w‖ ≤ 140 * M) := by
  obtain ⟨J, hJ, hJc, hdJ, hreJ⟩ := exists_normalizedLog (by norm_num) hf hnz
  refine ⟨J, hJ, hJc, hdJ, hreJ, ?_⟩
  intro w hw
  have h := norm_le_of_re_le hM (by norm_num : (35 / 32 : ℝ) < 71 / 64)
    hJ hJc (fun w hw ↦ by rw [← hreJ w hw]; exact hbound w hw) hw
  convert h using 1; ring

/-- The radii `71/64`, `35/32`, `17/16` yield the derivative constant `4480`. -/
theorem norm_logDeriv_le_4480 {M : ℝ} {c z : ℂ} {f : ℂ → ℂ}
    (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (ball c (71 / 64)))
    (hnz : ∀ w ∈ ball c (71 / 64), f w ≠ 0)
    (hbound : ∀ w ∈ ball c (71 / 64), Real.log ‖f w‖ - Real.log ‖f c‖ ≤ M)
    (hz : z ∈ closedBall c (17 / 16)) :
    ‖deriv f z / f z‖ ≤ 4480 * M := by
  have h := norm_logDeriv_le hM
    (by norm_num : (17 / 16 : ℝ) < 35 / 32)
    (by norm_num : (35 / 32 : ℝ) < 71 / 64) hf hnz hbound hz
  convert h using 1; ring

/-- The inverse-function estimate at the small-conductor radius. -/
theorem norm_inv_le_exp_140 {M : ℝ} {c z : ℂ} {f : ℂ → ℂ}
    (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (ball c (71 / 64)))
    (hnz : ∀ w ∈ ball c (71 / 64), f w ≠ 0)
    (hbound : ∀ w ∈ ball c (71 / 64), Real.log ‖f w‖ - Real.log ‖f c‖ ≤ M)
    (hz : z ∈ closedBall c (35 / 32)) :
    ‖(f z)⁻¹‖ ≤ Real.exp (140 * M) / ‖f c‖ := by
  have h := norm_inv_le hM (by norm_num : (35 / 32 : ℝ) < 71 / 64)
    hf hnz hbound hz
  convert h using 2; congr 1; ring

/-- A convenient interface with explicit bounds on the function and its center value. -/
theorem norm_logDeriv_le_4480_log_div {a b : ℝ} {c z : ℂ} {f : ℂ → ℂ}
    (ha : 0 < a) (hab : a < b)
    (hf : AnalyticOnNhd ℂ f (ball c (71 / 64)))
    (hnz : ∀ w ∈ ball c (71 / 64), f w ≠ 0)
    (hc : a ≤ ‖f c‖) (hbound : ∀ w ∈ ball c (71 / 64), ‖f w‖ ≤ b)
    (hz : z ∈ closedBall c (17 / 16)) :
    ‖deriv f z / f z‖ ≤ 4480 * Real.log (b / a) := by
  apply norm_logDeriv_le_4480
    (Real.log_pos ((one_lt_div ha).mpr hab)) hf hnz _ hz
  intro w hw
  exact log_norm_sub_le_log_div ha hc (hbound w hw) (hnz w hw)

end Erdos287.LogDerivative
