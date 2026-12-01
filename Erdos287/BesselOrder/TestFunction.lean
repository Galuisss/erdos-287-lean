import Erdos287.BesselOrder.Difference
import Erdos287.KernelIntegrals.UniformAverage
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A fixed smooth nonnegative probability density in logarithmic coordinates. -/

namespace Erdos287.BesselOrder

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

/-- A fixed smooth cutoff, independent of every sieve parameter. -/
def spectralCutoff : ℝ → ℝ := KernelIntegrals.averagedCutoff 16

/-- Its negative derivative is a genuine compactly supported probability density. -/
def logDensity (t : ℝ) : ℝ := -deriv spectralCutoff t

lemma spectralCutoff_contDiff : ContDiff ℝ ∞ spectralCutoff :=
  KernelIntegrals.averagedCutoff_contDiff 16

lemma deriv_spectralCutoff_contDiff : ContDiff ℝ ∞ (deriv spectralCutoff) :=
  contDiff_infty_iff_deriv.mp spectralCutoff_contDiff |>.2

lemma logDensity_contDiff : ContDiff ℝ ∞ logDensity :=
  deriv_spectralCutoff_contDiff.neg

lemma logDensity_nonneg (t : ℝ) : 0 ≤ logDensity t :=
  neg_nonneg.mpr ((KernelIntegrals.averagedCutoff_antitone 16).deriv_nonpos)

lemma logDensity_eq_zero_left {t : ℝ} (ht : t ≤ 0) : logDensity t = 0 := by
  have hm : IsLocalMax spectralCutoff t := by
    apply Filter.Eventually.of_forall
    intro y
    change spectralCutoff y ≤ spectralCutoff t
    rw [show spectralCutoff t = 1 from KernelIntegrals.averagedCutoff_eq_one ht]
    exact (KernelIntegrals.averagedCutoff_bounds 16 y).2
  simp [logDensity, hm.deriv_eq_zero]

lemma logDensity_eq_zero_right {t : ℝ} (ht : 1 ≤ t) : logDensity t = 0 := by
  have hm : IsLocalMin spectralCutoff t := by
    apply Filter.Eventually.of_forall
    intro y
    change spectralCutoff t ≤ spectralCutoff y
    rw [show spectralCutoff t = 0 from KernelIntegrals.averagedCutoff_eq_zero ht]
    exact (KernelIntegrals.averagedCutoff_bounds 16 y).1
  simp [logDensity, hm.deriv_eq_zero]

lemma support_logDensity : Function.support logDensity ⊆ Ioc 0 1 := by
  intro t ht
  constructor
  · by_contra h
    exact ht (logDensity_eq_zero_left (by linarith))
  · by_contra h
    exact ht (logDensity_eq_zero_right (by linarith))

lemma logDensity_hasCompactSupport : HasCompactSupport logDensity :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_logDensity.trans Ioc_subset_Icc_self)

lemma logDensity_integrable : Integrable logDensity :=
  logDensity_contDiff.continuous.integrable_of_hasCompactSupport logDensity_hasCompactSupport

/-- Exact normalization, obtained by the fundamental theorem of calculus. -/
theorem integral_logDensity : (∫ t : ℝ, logDensity t) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset support_logDensity]
  change (∫ t in (0 : ℝ)..1, -deriv spectralCutoff t) = 1
  rw [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ ↦ spectralCutoff_contDiff.differentiable (by simp) _)
    (deriv_spectralCutoff_contDiff.continuous.intervalIntegrable _ _)]
  rw [show spectralCutoff 1 = 0 from KernelIntegrals.averagedCutoff_eq_zero (by norm_num),
    show spectralCutoff 0 = 1 from KernelIntegrals.averagedCutoff_eq_one (by norm_num)]
  norm_num

/-- The physical argument corresponding to a logarithmic coordinate. -/
def logArgument (Y t : ℝ) : ℝ := Real.exp t / (1000 * Y)

/-- A concrete smooth test function on the positive real axis. -/
def phi (Y x : ℝ) : ℝ :=
  if 0 < x then logDensity (Real.log x + Real.log (1000 * Y)) else 0

lemma logArgument_pos {Y : ℝ} (hY : 0 < Y) (t : ℝ) : 0 < logArgument Y t := by
  unfold logArgument
  positivity

lemma logArgument_support_bounds {Y t : ℝ} (hY : 1 ≤ Y)
    (ht : t ∈ Function.support logDensity) :
    0 < logArgument Y t ∧ logArgument Y t ≤ 1 / 100 ∧ Y * logArgument Y t ≤ 2 := by
  have ht' := support_logDensity ht
  have hexp : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr ht'.2).trans Real.exp_one_lt_three.le
  have hYp : 0 < Y := by linarith
  refine ⟨logArgument_pos hYp t, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 1000 * Y)).mpr
    nlinarith
  · unfold logArgument
    have heq : Y * (Real.exp t / (1000 * Y)) = Real.exp t / 1000 := by field_simp
    rw [heq]
    linarith

lemma phi_nonneg (Y x : ℝ) : 0 ≤ phi Y x := by
  unfold phi
  split_ifs
  · exact logDensity_nonneg _
  · rfl

/-- The test function has total mass one for the exact measure `dx/x`. -/
theorem integral_phi_div (Y : ℝ) : (∫ x in Ioi (0 : ℝ), phi Y x / x) = 1 := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • logDensity (Real.log x + Real.log (1000 * Y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp [phi, hxp, smul_eq_mul, div_eq_mul_inv, mul_comm]
    _ = ∫ t : ℝ, logDensity (t + Real.log (1000 * Y)) := by
      convert! integral_comp_log_Ioi_zero (fun t ↦ logDensity (t + Real.log (1000 * Y))) using 1
    _ = 1 := by
      rw [integral_add_right_eq_self]
      exact integral_logDensity

/-- The test is smooth in logarithmic coordinates. -/
lemma phi_log_contDiff (Y : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ phi Y (Real.exp t)) := by
  simp only [phi, Real.exp_pos, ite_true, Real.log_exp]
  exact logDensity_contDiff.comp (contDiff_id.add contDiff_const)

end
end Erdos287.BesselOrder
