import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The real-order modified Bessel kernel used in the fixed-modulus spectral bound. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology

/-- The positive integral representation of the modified Bessel function. -/
def integrand (r w t : ℝ) : ℝ := exp (-w * cosh t) * cosh (r * t)

/-- The modified Bessel kernel of real order. -/
def K (r w : ℝ) : ℝ := ∫ t in Ici (0 : ℝ), integrand r w t

lemma continuous_integrand (r w : ℝ) : Continuous (integrand r w) := by
  unfold integrand
  fun_prop

lemma integrand_nonneg (r w t : ℝ) : 0 ≤ integrand r w t := by
  exact mul_nonneg (exp_pos _).le (cosh_pos _).le

lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  have h := exp_le_exp.mpr (show -x ≤ x by linarith)
  linarith

lemma sq_le_four_cosh {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 4 * cosh t := by
  rw [cosh_eq]
  have h := quadratic_le_exp_of_nonneg ht
  have h' := exp_pos (-t)
  nlinarith

/-- A Gaussian majorant, uniform when the positive kernel argument is bounded below. -/
lemma integrand_le_gaussian (r : ℝ) {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    integrand r w t ≤ exp (2 * r ^ 2 / w) * exp (-(w / 8) * t ^ 2) := by
  have hc : cosh (r * t) ≤ exp (|r| * t) := by
    rw [← cosh_abs, abs_mul, abs_of_nonneg ht]
    exact cosh_le_exp_of_nonneg (mul_nonneg (abs_nonneg _) ht)
  have hq : |r| * t ≤ w / 8 * t ^ 2 + 2 * r ^ 2 / w := by
    have h : |r| * t - w / 8 * t ^ 2 ≤ 2 * r ^ 2 / w := by
      apply (le_div_iff₀ hw).mpr
      nlinarith [sq_nonneg (w * t - 4 * |r|), sq_abs r]
    linarith
  calc
    integrand r w t ≤ exp (-w * cosh t) * exp (|r| * t) :=
      mul_le_mul_of_nonneg_left hc (exp_pos _).le
    _ = exp (-w * cosh t + |r| * t) := (exp_add _ _).symm
    _ ≤ exp (2 * r ^ 2 / w - w / 8 * t ^ 2) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (sq_le_four_cosh ht) hw.le]
    _ = exp (2 * r ^ 2 / w) * exp (-(w / 8) * t ^ 2) := by rw [← exp_add]; congr 1; ring

/-- The integral defining `K` converges for every real order and positive argument. -/
theorem integrable_integrand (r : ℝ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (integrand r w) (Ici 0) := by
  apply Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < w / 8 by positivity)).const_mul
    (exp (2 * r ^ 2 / w))).integrableOn
    (continuous_integrand r w).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg r w t)]
  exact integrand_le_gaussian r hw ht

lemma integrand_antitone_argument (r t : ℝ) {w v : ℝ} (hwv : w ≤ v) :
    integrand r v t ≤ integrand r w t := by
  apply mul_le_mul_of_nonneg_right _ (cosh_pos _).le
  apply exp_le_exp.mpr
  nlinarith [cosh_pos t]

/-- Continuity in the argument on each closed positive half-line. -/
theorem continuousOn_K (r : ℝ) {a : ℝ} (ha : 0 < a) : ContinuousOn (K r) (Ici a) := by
  intro w hw
  apply continuousWithinAt_of_dominated (bound := integrand r a)
  · exact .of_forall fun v ↦ (continuous_integrand r v).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg r v t)]
    exact integrand_antitone_argument r t hv
  · exact integrable_integrand r ha
  · exact .of_forall fun t ↦ by unfold integrand; fun_prop

end
end Erdos287.SpectralKernel
