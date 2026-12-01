import Erdos287.BesselOrder.TestFunction

/-! Smoothness, compact support, and numerical support bounds of the concrete test. -/

namespace Erdos287.BesselOrder

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

/-- All derivatives needed by the later transform estimates have fixed numerical bounds. -/
theorem logDensity_derivative_bound (j : ℕ) (hj : j ≤ 16) (t : ℝ) :
    |iteratedDeriv j logDensity t| ≤ (68 : ℝ) ^ (j + 1) := by
  change |iteratedDeriv j (fun t ↦ -deriv spectralCutoff t) t| ≤ _
  rw [iteratedDeriv_fun_neg, abs_neg, ← iteratedDeriv_succ']
  simpa only [spectralCutoff, Nat.cast_ofNat, show (4 : ℝ) * 16 + 4 = 68 by norm_num] using
    KernelIntegrals.averagedCutoff_derivative_bound 16 (j + 1) (by omega) t

lemma phi_support {Y : ℝ} (hY : 0 < Y) :
    Function.support (phi Y) ⊆ Icc (1 / (1000 * Y)) (3 / (1000 * Y)) := by
  intro x hx
  have hxp : 0 < x := by
    by_contra h
    exact hx (by simp [phi, h])
  have hD : logDensity (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa [phi, hxp] using hx
  have ht := support_logDensity hD
  have hC : 0 < 1000 * Y := by positivity
  have hexp : Real.exp (Real.log x + Real.log (1000 * Y)) = x * (1000 * Y) := by
    rw [Real.exp_add, Real.exp_log hxp, Real.exp_log hC]
  have hlo := Real.exp_le_exp.mpr ht.1.le
  have hhi := (Real.exp_le_exp.mpr ht.2).trans Real.exp_one_lt_three.le
  rw [hexp, Real.exp_zero] at hlo
  rw [hexp] at hhi
  constructor
  · exact (div_le_iff₀ hC).mpr hlo
  · exact (le_div_iff₀ hC).mpr hhi

lemma phi_hasCompactSupport {Y : ℝ} (hY : 0 < Y) : HasCompactSupport (phi Y) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (phi_support hY)

lemma tsupport_phi_subset_positive {Y : ℝ} (hY : 0 < Y) :
    tsupport (phi Y) ⊆ Ioi 0 := by
  have hs : tsupport (phi Y) ⊆ Icc (1 / (1000 * Y)) (3 / (1000 * Y)) :=
    closure_minimal (phi_support hY) isClosed_Icc
  intro x hx
  have h := (hs hx).1
  exact lt_of_lt_of_le (by positivity) h

lemma phi_contDiffOn_positive (Y : ℝ) : ContDiffOn ℝ ∞ (phi Y) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have hlog : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.log y + Real.log (1000 * Y)) x :=
    (Real.contDiffAt_log.mpr hx'.ne').add contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  apply (logDensity_contDiff.contDiffAt.comp x hlog).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx'] with y hy
  simp [phi, hy]

lemma phi_support_small {Y x : ℝ} (hY : 1 ≤ Y) (hx : x ∈ Function.support (phi Y)) :
    0 < x ∧ x ≤ 1 / 100 ∧ 1 / 1000 ≤ Y * x ∧ Y * x ≤ 3 / 1000 := by
  have hYp : 0 < Y := by linarith
  have hC : 0 < 1000 * Y := by positivity
  have hb := phi_support hYp hx
  have hlo := (div_le_iff₀ hC).mp hb.1
  have hhi := (le_div_iff₀ hC).mp hb.2
  refine ⟨lt_of_lt_of_le (by positivity) hb.1, ?_, ?_, ?_⟩ <;> nlinarith

/-- The numerical support window from the source, for the actual smooth test. -/
theorem phi_source_support {Y x : ℝ} (hY : 1 ≤ Y) (hx : x ∈ Function.support (phi Y)) :
    Real.exp (-10) ≤ Y * x ∧ Y * x ≤ Real.exp 10 ∧ x ≤ 1 / 100 := by
  have hb := phi_support_small hY hx
  have he : (1000 : ℝ) ≤ Real.exp 10 := by
    calc
      1000 ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hn : Real.exp (-10) ≤ 1 / 1000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  refine ⟨hn.trans hb.2.2.1, ?_, hb.2.1⟩
  linarith [hb.2.2.2]

end
end Erdos287.BesselOrder
