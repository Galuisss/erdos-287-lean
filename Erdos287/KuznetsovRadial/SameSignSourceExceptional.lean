import Erdos287.KuznetsovRadial.SameSignSourceRegular

/-! Exact native inverse-source multiplier on the entire actual 7/64 exceptional interval. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma sameSignVolterraKTransform_neg_order {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ) :
    sameSignVolterraKTransform g hY (-ν) = sameSignVolterraKTransform g hY ν := by
  unfold sameSignVolterraKTransform
  simp only [BesselTransform.K_neg_order]

theorem sameSignVolterraKTransform_eq_exceptional_pos {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    sameSignVolterraKTransform g hY (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  have ht : (r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
  have ho : 2 * Complex.I * ((r : ℂ) * Complex.I) = -(((2 * r : ℝ) : ℂ)) := by
    push_cast
    linear_combination (2 * (r : ℂ)) * Complex.I_sq
  have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) ∈ BesselConnection.orderStrip := by
    rw [ho]
    change -(1 / 2 : ℝ) < (-(((2 * r : ℝ) : ℂ))).re ∧ (-(((2 * r : ℝ) : ℂ))).re < 1 / 2
    simp only [Complex.neg_re, Complex.ofReal_re]
    constructor <;> linarith
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * ((r : ℂ) * Complex.I))) ≠ 0 := by
    have hp : 0 < Real.sin (2 * Real.pi * r) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by nlinarith [Real.pi_pos])
    rw [ho, show (Real.pi : ℂ) * -(((2 * r : ℝ) : ℂ)) =
      ((-(2 * Real.pi * r) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.ne')
  have hh := sameSignVolterraKTransform_eq_nativeDI g hY ht hν hs
  rw [ho, sameSignVolterraKTransform_neg_order] at hh
  have hd : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = (((Real.pi * r : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]
  simpa only [hd] using hh

/-- The genuine K/DI bridge on the full closed exceptional interval, including r=0. -/
theorem sameSignVolterraKTransform_eq_exceptional {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (7 : ℝ) / 64) :
    sameSignVolterraKTransform g (lt_of_lt_of_le zero_lt_one hY) (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  rcases eq_or_lt_of_le hr with h | h
  · have hz : r = 0 := h.symm
    subst r
    simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Real.cosh_zero, Real.cos_zero,
      Complex.ofReal_one] using sameSignVolterraKTransform_eq_regular g hY 0
  · exact sameSignVolterraKTransform_eq_exceptional_pos g _ h (by linarith)

end

end Erdos287.KuznetsovRadial
