module

public import Erdos287.KuznetsovRadial.SameSignMehlerFourier
public import Erdos287.LogTanhFourier.SechComplex

/-! The complete Mehler identity on the actual complex K-order strip. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 700000

def mehlerComplexAngle (ν : ℂ) (A θ : ℝ) : ℂ :=
  Complex.exp (ν * (mehlerAngleHeight A θ : ℂ)) * (mehlerAngleWeight A θ : ℂ)

def mehlerComplexJoint (ν : ℂ) (A : ℝ) (vθ : ℝ × ℝ) : ℂ :=
  mehlerComplexAngle ν A vθ.2 *
    (Complex.exp (ν * ((vθ.1 - mehlerAngleHeight A vθ.2 : ℝ) : ℂ)) /
      (Real.cosh (vθ.1 - mehlerAngleHeight A vθ.2) : ℂ))

lemma continuous_mehlerComplexAngle (ν : ℂ) (A : ℝ) : Continuous (mehlerComplexAngle ν A) := by
  exact (Complex.continuous_exp.comp
    ((continuous_const : Continuous (fun _ : ℝ => ν)).mul
      (Complex.continuous_ofReal.comp (continuous_mehlerAngleHeight A)))).mul
    (Complex.continuous_ofReal.comp (continuous_mehlerAngleWeight A))

lemma continuous_mehlerComplexJoint (ν : ℂ) (A : ℝ) : Continuous (mehlerComplexJoint ν A) := by
  have hh : Continuous (fun vθ : ℝ × ℝ => vθ.1 - mehlerAngleHeight A vθ.2) :=
    continuous_fst.sub ((continuous_mehlerAngleHeight A).comp continuous_snd)
  exact ((continuous_mehlerComplexAngle ν A).comp continuous_snd).mul
    ((Complex.continuous_exp.comp
      ((continuous_const : Continuous (fun _ : ℝ × ℝ => ν)).mul (Complex.continuous_ofReal.comp hh))).div
      (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp hh))
      (fun vθ => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'))

lemma integrable_mehlerComplexJoint {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    Integrable (mehlerComplexJoint ν A) (volume.prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hm := (continuous_mehlerComplexJoint ν A).aestronglyMeasurable
    (μ := volume.prod (volume.restrict (Ioc (0 : ℝ) Real.pi)))
  apply (integrable_prod_iff' hm).mpr
  constructor
  · apply Eventually.of_forall
    intro θ
    change Integrable (fun v : ℝ => mehlerComplexAngle ν A θ *
      (Complex.exp (ν * ((v - mehlerAngleHeight A θ : ℝ) : ℂ)) /
        (Real.cosh (v - mehlerAngleHeight A θ) : ℂ)))
    exact (((sech_complex_integral ν hν).1).comp_sub_right (mehlerAngleHeight A θ)).const_mul _
  · have he (θ : ℝ) : (∫ v : ℝ, ‖mehlerComplexJoint ν A (v, θ)‖) =
        ‖mehlerComplexAngle ν A θ‖ *
          ∫ v : ℝ, ‖Complex.exp (ν * (v : ℂ)) / (Real.cosh v : ℂ)‖ := by
      simp only [mehlerComplexJoint, norm_mul]
      rw [integral_const_mul]
      have ht := integral_add_right_eq_self
        (fun v : ℝ => ‖Complex.exp (ν * (v : ℂ)) / (Real.cosh v : ℂ)‖)
        (-mehlerAngleHeight A θ) (μ := (volume : Measure ℝ))
      simpa only [sub_eq_add_neg] using congrArg (fun z : ℝ => ‖mehlerComplexAngle ν A θ‖ * z) ht
    simp_rw [he]
    exact (((continuous_mehlerComplexAngle ν A).norm).mul_const _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma mehlerComplexJoint_eq (ν : ℂ) (A : ℝ) (vθ : ℝ × ℝ) :
    mehlerComplexJoint ν A vθ = Complex.exp (ν * (vθ.1 : ℂ)) * mehlerSechJoint A vθ := by
  have he : Complex.exp (ν * (mehlerAngleHeight A vθ.2 : ℂ)) *
      Complex.exp (ν * ((vθ.1 - mehlerAngleHeight A vθ.2 : ℝ) : ℂ)) =
        Complex.exp (ν * (vθ.1 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [mehlerComplexJoint, mehlerComplexAngle, mehlerSechJoint, div_eq_mul_inv]
  linear_combination (mehlerAngleWeight A vθ.2 : ℂ) *
    (Real.cosh (vθ.1 - mehlerAngleHeight A vθ.2) : ℂ)⁻¹ * he

/-- The complete native Mehler identity, with absolute convergence throughout the K-order strip. -/
theorem integral_mehlerRow_complex {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    (∫ v : ℝ, Complex.exp (ν * (v : ℂ)) * mehlerRow A v) =
      (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹ * ∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ := by
  have hj := integrable_mehlerComplexJoint hν A
  have hh := integral_integral_swap (f := fun v θ : ℝ => mehlerComplexJoint ν A (v, θ)) hj
  have hl : (∫ v : ℝ, ∫ θ : ℝ in Ioc 0 Real.pi, mehlerComplexJoint ν A (v, θ)) =
      (Real.pi : ℂ) * ∫ v : ℝ, Complex.exp (ν * (v : ℂ)) * mehlerRow A v := by
    simp_rw [mehlerComplexJoint_eq, integral_const_mul, integral_mehlerSechJoint]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun v => by ring))
  have hr : (∫ θ : ℝ in Ioc 0 Real.pi, ∫ v : ℝ, mehlerComplexJoint ν A (v, θ)) =
      ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2)) *
        ∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ := by
    have he (θ : ℝ) : (∫ v : ℝ, mehlerComplexJoint ν A (v, θ)) =
        ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2)) * mehlerComplexAngle ν A θ := by
      simp only [mehlerComplexJoint]
      rw [integral_const_mul]
      have ht := integral_add_right_eq_self
        (fun v : ℝ => Complex.exp (ν * (v : ℂ)) / (Real.cosh v : ℂ))
        (-mehlerAngleHeight A θ) (μ := (volume : Measure ℝ))
      have ht' : (∫ v : ℝ, Complex.exp (ν * ((v - mehlerAngleHeight A θ : ℝ) : ℂ)) /
          (Real.cosh (v - mehlerAngleHeight A θ) : ℂ)) =
          (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2) := by
        simpa only [sub_eq_add_neg] using ht.trans (sech_complex_integral ν hν).2
      rw [ht']
      ring
    simp_rw [he]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [hl, hr] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hh]
  ring

end

end Erdos287.KuznetsovRadial
