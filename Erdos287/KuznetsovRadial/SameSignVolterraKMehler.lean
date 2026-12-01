import Erdos287.KuznetsovRadial.SameSignVolterraKSource
import Erdos287.KuznetsovRadial.SameSignMehlerBounds

/-! The actual inverse-source K transform is its absolutely integrable native Mehler spectrum. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def volterraMehlerJoint {Y : ℝ} (g : LogTest Y) (ν : ℂ) (qv : ℝ × ℝ) : ℂ :=
  (Complex.cosh (ν * (qv.2 : ℂ)) * mehlerRow qv.1 qv.2) * ((qv.1 : ℂ) * shiftedHankelSource g qv.1)

lemma integrable_volterraMehlerJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (volterraMehlerJoint g ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hH := continuous_shiftedHankelSource g hY
  have hrow : Continuous (fun qv : ℝ × ℝ => mehlerRow qv.1 qv.2) := by
    apply Complex.continuous_ofReal.comp
    apply continuous_const.div (by fun_prop)
    intro qv
    exact (Real.sqrt_pos.mpr (by positivity : 0 < 1 + qv.1 ^ 2 + (Real.sinh qv.2) ^ 2)).ne'
  have hc : Continuous (volterraMehlerJoint g ν) := by
    unfold volterraMehlerJoint
    fun_prop
  apply ((integrable_shiftedHankelSource_weight g hY).norm.mul_prod
    (integrable_cosh_order_div_cosh hν)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun qv => by
    change ‖volterraMehlerJoint g ν qv‖ ≤ ‖(qv.1 : ℂ) * shiftedHankelSource g qv.1‖ *
      (‖Complex.cosh (ν * (qv.2 : ℂ))‖ / Real.cosh qv.2)
    rw [volterraMehlerJoint, norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_mehlerRow_le_cosh_inv _ _) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring))

lemma mehlerRow_eq_laplace_denominator (q v : ℝ) :
    mehlerRow q v = ((1 / Real.sqrt ((Real.cosh v) ^ 2 + q ^ 2) : ℝ) : ℂ) := by
  unfold mehlerRow
  congr 3
  nlinarith only [Real.cosh_sq_sub_sinh_sq v]

/-- The actual native K multiplier is the genuine Mehler radial spectrum, with complete Fubini. -/
theorem sameSignVolterraKTransform_eq_mehler {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ∫ q : ℝ in Ioi 0, mehlerCoshRow ν q * ((q : ℂ) * shiftedHankelSource g q) := by
  have hj := integrable_volterraMehlerJoint g hY hν
  rw [sameSignVolterraKTransform_eq_laplace g hY hν]
  simp_rw [sameSignVolterraLaplace_eq_hankelKernel g hY (Real.cosh_pos _)]
  calc
    _ = ∫ v : ℝ in Ioi 0, ∫ q : ℝ in Ioi 0, volterraMehlerJoint g ν (q, v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only
      rw [volterraMehlerJoint, mehlerRow_eq_laplace_denominator]
      ring
    _ = ∫ q : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, volterraMehlerJoint g ν (q, v) :=
      integral_integral_swap (f := fun v q : ℝ => volterraMehlerJoint g ν (q, v)) hj.swap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only [volterraMehlerJoint, mehlerCoshRow]
      rw [integral_mul_const]

theorem sameSignVolterraKTransform_eq_angular {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) *
        ∫ q : ℝ in Ioi 0, ((q : ℂ) * shiftedHankelSource g q) *
          (∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν q θ) := by
  rw [sameSignVolterraKTransform_eq_mehler g hY hν]
  simp_rw [mehlerCoshRow_eq_angular hν]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  dsimp only
  ring

end

end Erdos287.KuznetsovRadial
