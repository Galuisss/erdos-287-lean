import Erdos287.BesselTransform.ConcreteTest
import Erdos287.ClassicalDI.Bessel.Continuity
import Erdos287.ClassicalDI.Bessel.SourceLower

/-! The true uniform sign and coercivity of the exchange test, including the zero endpoint. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselOrder Erdos287.BesselTransform
open scoped Topology

def clippedExceptionalOrder (r : ℝ) : Icc (0 : ℝ) (1 / 4) :=
  ⟨max 0 (min (1 / 4) r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clippedExceptionalOrder_continuous : Continuous clippedExceptionalOrder := by
  unfold clippedExceptionalOrder
  fun_prop

lemma clippedExceptionalOrder_coe {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (clippedExceptionalOrder r).val = r := by
  simp only [clippedExceptionalOrder, min_eq_right hr', max_eq_right hr]

/-- A continuous extension of the actual normalized same-sign exchange multiplier. -/
def sourceExceptionalWeight (Y : ℝ) (hY : 1 ≤ Y) : C(ℝ, ℂ) :=
  ⟨fun r => BesselTransform.sameSignTransform (sourceLogTest Y hY).physical
      (((clippedExceptionalOrder r).val : ℂ) * Complex.I) /
    (Real.cos (Real.pi * (clippedExceptionalOrder r).val) : ℂ), by
    exact ((continuous_sameSignTransform_exceptional (sourceLogTest Y hY) hY).comp clippedExceptionalOrder_continuous).div
      (by fun_prop) (fun r => Complex.ofReal_ne_zero.mpr
        (cos_exceptional_pos (clippedExceptionalOrder r).property.1 (clippedExceptionalOrder r).property.2).ne')⟩

lemma sourceExceptionalWeight_apply (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    sourceExceptionalWeight Y hY r = BesselTransform.sameSignTransform (sourceLogTest Y hY).physical ((r : ℂ) * Complex.I) /
      (Real.cos (Real.pi * r) : ℂ) := by
  simp only [sourceExceptionalWeight, ContinuousMap.coe_mk, clippedExceptionalOrder_coe hr hr']

lemma sourceExceptionalWeight_positive_order (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sourceExceptionalWeight Y hY r = (exceptionalTransform Y r / Real.cos (Real.pi * r) : ℝ) := by
  rw [sourceExceptionalWeight_apply Y hY hr.le hr']
  have hg : (sourceLogTest Y hY).physical = fun x => (phi Y x : ℂ) := funext (sourceLogTest_physical Y hY)
  rw [hg, BesselTransform.sameSignTransform_ofReal (phi Y)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero),
    show Erdos287.BesselOrder.sameSignTransform (phi Y) ((r : ℂ) * Complex.I) = (exceptionalTransform Y r : ℂ) from sameSignTransformReal_exceptional (by linarith) hr hr', ← Complex.ofReal_div]

lemma sourceExceptionalWeight_coercive_positive (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤ -(sourceExceptionalWeight Y hY r).re := by
  rw [sourceExceptionalWeight_positive_order Y hY hr hr', Complex.ofReal_re]
  have hlo := neg_exceptionalTransform_lower hY hr hr'
  have hneg := exceptionalTransform_neg hY hr hr'
  have hcos := cos_exceptional_pos hr.le hr'
  have hdiv : -exceptionalTransform Y r ≤ -exceptionalTransform Y r / Real.cos (Real.pi * r) := by
    apply (le_div_iff₀ hcos).mpr
    have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * r)) (le_of_lt (neg_pos.mpr hneg))
    simpa only [mul_one] using hh
  simpa only [neg_div] using hlo.trans hdiv

theorem sourceExceptionalWeight_coercive (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤ -(sourceExceptionalWeight Y hY r).re := by
  have hc : Continuous (fun s : ℝ => Y ^ (2 * s) / 16) := by
    exact ((Real.continuous_const_rpow (by linarith : Y ≠ 0)).comp (continuous_const.mul continuous_id)).div_const 16
  apply le_on_closure (s := Ioc (0 : ℝ) (1 / 4))
    (fun s hs => sourceExceptionalWeight_coercive_positive Y hY hs.1 hs.2) hc.continuousOn
      ((Complex.continuous_re.comp (sourceExceptionalWeight Y hY).continuous).neg.continuousOn)
  rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1 / 4)]
  exact ⟨hr, hr'⟩

end
end Erdos287.ClassicalDI.Bessel
