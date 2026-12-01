import Erdos287.KuznetsovRadial.SameSignVolterraKMehler

/-! Absolute radial-angular integration of the actual inverse-source spectrum. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def mehlerSourceWeight (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (ν * (Real.arsinh x : ℂ)) / (Real.cosh (Real.arsinh x) : ℂ)

lemma continuous_mehlerSourceWeight (ν : ℂ) : Continuous (mehlerSourceWeight ν) :=
  (Complex.continuous_exp.comp
    ((continuous_const : Continuous (fun _ : ℝ => ν)).mul
      (Complex.continuous_ofReal.comp Real.continuous_arsinh))).div
    (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp Real.continuous_arsinh))
    (fun x => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

lemma norm_mehlerSourceWeight_le_two {ν : ℂ} (hν : |ν.re| < 1) (x : ℝ) :
    ‖mehlerSourceWeight ν x‖ ≤ 2 := norm_exp_div_cosh_le_two hν _

lemma mehlerComplexAngle_eq_sourceWeight (ν : ℂ) (q θ : ℝ) :
    mehlerComplexAngle ν q θ = mehlerSourceWeight ν (q * Real.cos θ) := by
  simp only [mehlerComplexAngle, mehlerSourceWeight, mehlerAngleWeight, mehlerAngleHeight,
    Complex.ofReal_div, Complex.ofReal_one]
  ring

def volterraAngularJoint {Y : ℝ} (g : LogTest Y) (ν : ℂ) (qθ : ℝ × ℝ) : ℂ :=
  ((qθ.1 : ℂ) * shiftedHankelSource g qθ.1) * mehlerComplexAngle ν qθ.1 qθ.2

lemma continuous_volterraAngularJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ) :
    Continuous (volterraAngularJoint g ν) := by
  have hH := continuous_shiftedHankelSource g hY
  have hU : Continuous (fun qθ : ℝ × ℝ => qθ.1 * Real.cos qθ.2) := by fun_prop
  have hA : Continuous (fun qθ : ℝ × ℝ => mehlerComplexAngle ν qθ.1 qθ.2) := by
    simpa only [mehlerComplexAngle_eq_sourceWeight, Function.comp_def] using
      (continuous_mehlerSourceWeight ν).comp hU
  exact ((Complex.continuous_ofReal.comp continuous_fst).mul (hH.comp continuous_fst)).mul hA

theorem integrable_volterraAngularJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Integrable (volterraAngularJoint g ν)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hconst : IntegrableOn (fun _θ : ℝ => (2 : ℝ)) (Ioc 0 Real.pi) := integrableOn_const (by simp)
  apply ((integrable_shiftedHankelSource_weight g hY).norm.mul_prod hconst).mono'
    (continuous_volterraAngularJoint g hY ν).aestronglyMeasurable
  exact Eventually.of_forall (fun qθ => by
    change ‖volterraAngularJoint g ν qθ‖ ≤ ‖(qθ.1 : ℂ) * shiftedHankelSource g qθ.1‖ * 2
    rw [volterraAngularJoint, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mehlerComplexAngle_le_two hν _ _) (norm_nonneg _))

theorem sameSignVolterraKTransform_eq_angular_double {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    sameSignVolterraKTransform g hY ν =
      ((1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹) *
        ∫ q : ℝ in Ioi 0, ∫ θ : ℝ in Ioc 0 Real.pi, volterraAngularJoint g ν (q, θ) := by
  rw [sameSignVolterraKTransform_eq_angular g hY hν]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  dsimp only [volterraAngularJoint]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]

end

end Erdos287.KuznetsovRadial
