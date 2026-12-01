import Erdos287.KuznetsovRadial.SameSignAbelInverse
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The actual positive Abel-energy Green integral with its exact logarithmic value. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def abelGreenPrimitive (s t r : ℝ) : ℝ :=
  -Real.log (Real.sqrt (s ^ 2 - r ^ 2) + Real.sqrt (t ^ 2 - r ^ 2))

def abelGreenIntegrand (s t r : ℝ) : ℝ :=
  r / (Real.sqrt (s ^ 2 - r ^ 2) * Real.sqrt (t ^ 2 - r ^ 2))

def abelGreenIntegral (s t : ℝ) : ℝ := ∫ r : ℝ in Ioc 1 t, abelGreenIntegrand s t r

lemma hasDerivAt_sqrt_square_difference {c r : ℝ} (hc : 0 < c ^ 2 - r ^ 2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (c ^ 2 - x ^ 2)) (-r / Real.sqrt (c ^ 2 - r ^ 2)) r := by
  have hh := (((hasDerivAt_id r).pow 2).const_sub (c ^ 2)).sqrt hc.ne'
  convert! hh using 1
  simp only [id_eq, Pi.pow_apply, pow_one, mul_one]
  ring

lemma abelGreenPrimitive_continuousOn {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    ContinuousOn (abelGreenPrimitive s t) (Icc 1 t) := by
  have hc : Continuous (fun r : ℝ => Real.sqrt (s ^ 2 - r ^ 2) + Real.sqrt (t ^ 2 - r ^ 2)) := by fun_prop
  have hn : ∀ r ∈ Icc 1 t, Real.sqrt (s ^ 2 - r ^ 2) + Real.sqrt (t ^ 2 - r ^ 2) ≠ 0 := by
    intro r hr
    have harg : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr harg) (Real.sqrt_nonneg _))
  exact (hc.continuousOn.log hn).neg

lemma hasDerivAt_abelGreenPrimitive {s t r : ℝ} (ht : 1 < t) (hst : t < s) (hr : r ∈ Ioo 1 t) :
    HasDerivAt (abelGreenPrimitive s t) (abelGreenIntegrand s t r) r := by
  have ha : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hb : 0 < t ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hA : 0 < Real.sqrt (s ^ 2 - r ^ 2) := Real.sqrt_pos.mpr ha
  have hB : 0 < Real.sqrt (t ^ 2 - r ^ 2) := Real.sqrt_pos.mpr hb
  have hh := ((hasDerivAt_sqrt_square_difference ha).add (hasDerivAt_sqrt_square_difference hb)).log
    (add_pos hA hB).ne' |>.neg
  simp only [Pi.add_apply, Pi.neg_apply] at hh
  convert! hh using 1
  simp only [abelGreenIntegrand]
  field_simp [hA.ne', hB.ne', (add_pos hA hB).ne']
  <;> ring

theorem integrable_abelGreenIntegrand {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    IntegrableOn (abelGreenIntegrand s t) (Ioc 1 t) := by
  apply intervalIntegral.integrableOn_deriv_of_nonneg (abelGreenPrimitive_continuousOn ht hst)
    (fun r hr => hasDerivAt_abelGreenPrimitive ht hst hr)
  intro r hr
  unfold abelGreenIntegrand
  have hrp : 0 ≤ r := by linarith [hr.1]
  positivity

/-- The genuine Abel-energy integral, including the integrable square-root endpoint. -/
theorem abelGreenIntegral_eq_log {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    abelGreenIntegral s t =
      Real.log ((Real.sqrt (s ^ 2 - 1) + Real.sqrt (t ^ 2 - 1)) / Real.sqrt (s ^ 2 - t ^ 2)) := by
  have hint : IntervalIntegrable (abelGreenIntegrand s t) volume 1 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (integrable_abelGreenIntegrand ht hst)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (abelGreenPrimitive_continuousOn ht hst) (fun r hr => hasDerivAt_abelGreenPrimitive ht hst hr) hint
  rw [intervalIntegral.integral_of_le ht.le] at hh
  change abelGreenIntegral s t = abelGreenPrimitive s t t - abelGreenPrimitive s t 1 at hh
  rw [hh]
  have hsum : 0 < Real.sqrt (s ^ 2 - 1) + Real.sqrt (t ^ 2 - 1) := by
    have hs : 0 < s ^ 2 - 1 := by nlinarith
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hs) (Real.sqrt_nonneg _)
  have hd : 0 < Real.sqrt (s ^ 2 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [Real.log_div hsum.ne' hd.ne']
  simp only [abelGreenPrimitive, sub_self, Real.sqrt_zero, add_zero, one_pow]
  ring

end

end Erdos287.KuznetsovRadial
