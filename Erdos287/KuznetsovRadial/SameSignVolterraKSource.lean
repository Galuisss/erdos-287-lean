import Erdos287.KuznetsovRadial.SameSignVolterraLaplace
import Erdos287.KuznetsovRadial.SameSignMehlerHalf

/-! Absolute native K integration of the actual Schwartz inverse source on the whole order strip. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma mehlerRow_zero (v : ℝ) : mehlerRow 0 v = ((1 / Real.cosh v : ℝ) : ℂ) := by
  have hh : 1 + (Real.sinh v) ^ 2 = (Real.cosh v) ^ 2 := by
    nlinarith only [Real.cosh_sq_sub_sinh_sq v]
  simp only [mehlerRow, zero_pow (by decide : 2 ≠ 0), add_zero, hh,
    Real.sqrt_sq (Real.cosh_pos v).le]

lemma integrable_cosh_order_div_cosh {ν : ℂ} (hν : |ν.re| < 1) :
    IntegrableOn (fun v : ℝ => ‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v) (Ioi 0) := by
  apply (integrable_mehlerCoshRow hν 0).norm.congr
  apply Eventually.of_forall
  intro v
  dsimp only
  rw [norm_mul, mehlerRow_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (Real.cosh_pos v))]
  ring

def volterraKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ) (pv : ℝ × ℝ) : ℂ :=
  (Real.exp (-pv.1 * Real.cosh pv.2) : ℂ) * sameSignVolterraQuotientSchwartz g hY pv.1 *
    Complex.cosh (ν * (pv.2 : ℂ))

lemma continuous_volterraKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ) :
    Continuous (volterraKSourceJoint g hY ν) := by
  unfold volterraKSourceJoint
  fun_prop

lemma integrable_volterraKSourceJoint_fiber {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ) (v : ℝ) :
    IntegrableOn (fun p : ℝ => volterraKSourceJoint g hY ν (p, v)) (Ioi 0) := by
  have hQ : IntegrableOn (sameSignVolterraQuotientSchwartz g hY) (Ioi (0 : ℝ)) :=
    (sameSignVolterraQuotientSchwartz g hY).integrable.integrableOn
  have he : Continuous (fun p : ℝ => (Real.exp (-p * Real.cosh v) : ℂ)) := by fun_prop
  have hh := hQ.bdd_mul he.aestronglyMeasurable
    (show ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ)), ‖(Real.exp (-p * Real.cosh v) : ℂ)‖ ≤ 1 by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      change 0 < p at hp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v]))
  change Integrable (fun p : ℝ => (Real.exp (-p * Real.cosh v) : ℂ) *
    sameSignVolterraQuotientSchwartz g hY p * Complex.cosh (ν * (v : ℂ)))
      (volume.restrict (Ioi (0 : ℝ)))
  exact hh.mul_const _

lemma integral_norm_volterraKSourceJoint_fiber_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (ν : ℂ) (v : ℝ) :
    (∫ p : ℝ in Ioi 0, ‖volterraKSourceJoint g hY ν (p, v)‖) ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
        (‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v)) 0
  have hInt : (∫ p : ℝ in Ioi 0, Real.exp (-Real.cosh v * p)) = 1 / Real.cosh v := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (Real.cosh_pos v))]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  calc
    _ ≤ ∫ p : ℝ in Ioi 0, (C * ‖Complex.cosh (ν * (v : ℂ))‖) * Real.exp (-Real.cosh v * p) := by
      apply integral_mono_ae (integrable_volterraKSourceJoint_fiber g hY ν v).norm (he.const_mul _)
      apply Eventually.of_forall
      intro p
      dsimp only
      rw [volterraKSourceJoint, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hQ : ‖sameSignVolterraQuotientSchwartz g hY p‖ ≤ C :=
        SchwartzMap.norm_le_seminorm ℂ _ p
      have hp : -p * Real.cosh v = -Real.cosh v * p := by ring
      rw [hp]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, hInt]; dsimp only [C]; ring

lemma integrable_volterraKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (volterraKSourceJoint g hY ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm := (continuous_volterraKSourceJoint g hY ν).aestronglyMeasurable
    (μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
  apply (integrable_prod_iff' hm).mpr
  constructor
  · exact Eventually.of_forall (integrable_volterraKSourceJoint_fiber g hY ν)
  · have hinner : AEStronglyMeasurable (fun v : ℝ =>
        ∫ p : ℝ in Ioi 0, ‖volterraKSourceJoint g hY ν (p, v)‖) (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuous_volterraKSourceJoint g hY ν).norm.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ioi (0 : ℝ)))).aestronglyMeasurable
    apply ((integrable_cosh_order_div_cosh hν).const_mul
      (SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY))).mono'
      hinner
    exact Eventually.of_forall (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
      exact integral_norm_volterraKSourceJoint_fiber_le g hY ν v)

def sameSignVolterraKTransform {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (sameSignVolterraSource g hY p / (p : ℂ)) * BesselTransform.K ν p

/-- Actual source K integration is the hyperbolic Laplace average on the full native order strip. -/
theorem sameSignVolterraKTransform_eq_laplace {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ∫ v : ℝ in Ioi 0, Complex.cosh (ν * (v : ℂ)) * sameSignVolterraLaplace g hY (Real.cosh v) := by
  have hj := integrable_volterraKSourceJoint g hY hν
  calc
    _ = ∫ p : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, volterraKSourceJoint g hY ν (p, v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only [sameSignVolterraKTransform]
      rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
        BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      unfold volterraKSourceJoint BesselTransform.kIntegrand
      ring
    _ = ∫ v : ℝ in Ioi 0, ∫ p : ℝ in Ioi 0, volterraKSourceJoint g hY ν (p, v) :=
      integral_integral_swap (f := fun p v : ℝ => volterraKSourceJoint g hY ν (p, v)) hj
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only [sameSignVolterraLaplace]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only
      rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
      unfold volterraKSourceJoint
      rw [show -Real.cosh v * p = -p * Real.cosh v by ring]
      ring

end

end Erdos287.KuznetsovRadial
