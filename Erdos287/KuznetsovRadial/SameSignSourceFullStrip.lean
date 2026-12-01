import Erdos287.KuznetsovRadial.SameSignSourceExceptional
import Erdos287.KuznetsovRadial.SameSignOrderContinuation

/-! The native K/DI source bridge on the whole positive Laplacian spectrum. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem sameSignVolterraKTransform_eq_nativeDI_fullStrip {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ nativeSourceOrderStrip) :
    sameSignVolterraKTransform g hY (2 * Complex.I * t) =
      -sameSignTransform g.physical t / (2 * Complex.cosh ((Real.pi : ℂ) * t)) := by
  rw [sameSignVolterraKTransform_eq_orderSource g hY hν]
  have hd := sameSignTransform_eq_neg_complexOrderSource_fullStrip g hY ht hν
  have he : complexOrderSource g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
    linear_combination hd
  rw [he, show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.cos_mul_I]
  ring

/-- Every exceptional positive eigenvalue is included, before imposing the 7/64 spectral bound. -/
theorem sameSignVolterraKTransform_eq_exceptional_full {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) :
    sameSignVolterraKTransform g (lt_of_lt_of_le zero_lt_one hY) (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  rcases eq_or_lt_of_le hr with h | h
  · have hz : r = 0 := h.symm
    subst r
    simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Real.cosh_zero, Real.cos_zero,
      Complex.ofReal_one] using sameSignVolterraKTransform_eq_regular g hY 0
  · have ht : (r : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') Complex.I_ne_zero
    have ho : 2 * Complex.I * ((r : ℂ) * Complex.I) = -(((2 * r : ℝ) : ℂ)) := by
      push_cast
      linear_combination (2 * (r : ℂ)) * Complex.I_sq
    have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) ∈ nativeSourceOrderStrip := by
      rw [ho]
      change |(-(((2 * r : ℝ) : ℂ))).re| < 1
      rw [Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
      linarith
    have hh := sameSignVolterraKTransform_eq_nativeDI_fullStrip g (lt_of_lt_of_le zero_lt_one hY) ht hν
    rw [ho, sameSignVolterraKTransform_neg_order] at hh
    have hd : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
      rw [show (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = (((Real.pi * r : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos]
    simpa only [hd] using hh

end

end Erdos287.KuznetsovRadial
