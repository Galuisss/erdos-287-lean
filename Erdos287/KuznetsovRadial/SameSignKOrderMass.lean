import Erdos287.KuznetsovRadial.SameSignVolterraKSource

/-! The actual integrable K-order mass and its precise positive-spectrum endpoint pole. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def kOrderMassJoint (ν : ℂ) (pv : ℝ × ℝ) : ℂ := BesselTransform.kIntegrand ν pv.1 pv.2

lemma integrable_kOrderMassJoint {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (kOrderMassJoint ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous (kOrderMassJoint ν) := by
    unfold kOrderMassJoint BesselTransform.kIntegrand
    fun_prop
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro v
    have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v)) 0
    have hcf : Continuous (fun p : ℝ => kOrderMassJoint ν (p, v)) := hc.comp (continuous_id.prodMk continuous_const)
    apply (he.mul_const ‖Complex.cosh (ν * (v : ℂ))‖).mono' hcf.aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    dsimp only [kOrderMassJoint, BesselTransform.kIntegrand]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show -p * Real.cosh v = -Real.cosh v * p by ring]
  · have he (v : ℝ) : (∫ p : ℝ in Ioi 0, ‖kOrderMassJoint ν (p, v)‖) =
        ‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v := by
      have hE : (∫ p : ℝ in Ioi 0, Real.exp (-p * Real.cosh v)) = 1 / Real.cosh v := by
        have hp (p : ℝ) : -p * Real.cosh v = -Real.cosh v * p := by ring
        simp_rw [hp]
        rw [integral_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v))]
        simp
      simp only [kOrderMassJoint, BesselTransform.kIntegrand, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [integral_mul_const, hE]
      ring
    simp_rw [he]
    exact integrable_cosh_order_div_cosh hν

theorem integrable_nativeK_order {ν : ℂ} (hν : |ν.re| < 1) :
    IntegrableOn (BesselTransform.K ν) (Ioi 0) := by
  apply (integrable_kOrderMassJoint hν).integral_prod_left.congr
  apply Eventually.of_forall
  intro p
  rw [BesselTransform.K, integral_Ici_eq_integral_Ioi]
  rfl

/-- The complete actual K mass on its full complex order strip. -/
theorem integral_nativeK_order {ν : ℂ} (hν : |ν.re| < 1) :
    (∫ p : ℝ in Ioi 0, BesselTransform.K ν p) =
      (Real.pi : ℂ) / (2 * Complex.cos ((Real.pi : ℂ) * ν / 2)) := by
  have hj := integrable_kOrderMassJoint hν
  calc
    _ = ∫ p : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, kOrderMassJoint ν (p, v) := by
      simp only [BesselTransform.K, integral_Ici_eq_integral_Ioi, kOrderMassJoint]
    _ = ∫ v : ℝ in Ioi 0, ∫ p : ℝ in Ioi 0, kOrderMassJoint ν (p, v) :=
      integral_integral_swap (f := fun p v : ℝ => kOrderMassJoint ν (p, v)) hj
    _ = mehlerCoshRow ν 0 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only [kOrderMassJoint, BesselTransform.kIntegrand, mehlerCoshRow]
      rw [integral_mul_const]
      have hp (p : ℝ) : -p * Real.cosh v = -Real.cosh v * p := by ring
      simp_rw [hp]
      rw [integral_complex_ofReal, integral_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v))]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
      rw [mehlerRow_zero]
      push_cast
      ring
    _ = _ := by
      rw [mehlerCoshRow_eq_angular hν]
      have he (θ : ℝ) : mehlerComplexAngle ν 0 θ = 1 := by
        simp only [mehlerComplexAngle, mehlerAngleHeight, zero_mul, Real.arsinh_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mehlerAngleWeight,
          Real.cosh_zero, div_one, Complex.ofReal_one, mul_one]
      simp only [he, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      ring

end

end Erdos287.KuznetsovRadial
