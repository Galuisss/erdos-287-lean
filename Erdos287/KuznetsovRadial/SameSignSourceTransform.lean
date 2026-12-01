import Erdos287.KuznetsovRadial.SameSignVolterraAngular
import Erdos287.KuznetsovRadial.SameSignOrderSource
import Erdos287.DoubleHeight.SourceHankelHalfPlane

/-! The actual Schwartz inverse source K multiplier is exactly the native DI same-sign transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform DoubleHeight
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem sameSignVolterraKTransform_eq_orderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) * complexOrderSource g ν := by
  rw [sameSignVolterraKTransform_eq_angular g hY hν]
  simp only [mehlerComplexAngle_eq_sourceWeight, shiftedHankelSource, hankelShiftRadius]
  change ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) *
      (∫ q : ℝ in Ioi 0, ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
        ∫ θ : ℝ in 0..Real.pi, sourceMehlerWeight ν (q * Real.cos θ)) = _
  rw [sourceHankel_mehlerPolar g hY hν]
  rfl

/-- Exact native DI multiplier normalization at every nonsingular strip parameter. -/
theorem sameSignVolterraKTransform_eq_nativeDI {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignVolterraKTransform g hY (2 * Complex.I * t) =
      -sameSignTransform g.physical t / (2 * Complex.cosh ((Real.pi : ℂ) * t)) := by
  have hb : |(2 * Complex.I * t).re| < 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [sameSignVolterraKTransform_eq_orderSource g hY hb]
  have hd := sameSignTransform_eq_neg_complexOrderSource g hY ht hν hs
  have hsource : complexOrderSource g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
    linear_combination hd
  rw [hsource, show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.cos_mul_I]
  ring

end

end Erdos287.KuznetsovRadial
