module

public import Erdos287.KuznetsovRadial.SameSignMehlerConvolution
public import Erdos287.LogTanhFourier.Sech
public import Mathlib.MeasureTheory.Integral.Prod

/-! The exact native Mehler Fourier identity from the real sech convolution and genuine Fubini. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000

def mehlerFourierPhase (w v : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I)

lemma norm_mehlerFourierPhase (w v : ℝ) : ‖mehlerFourierPhase w v‖ = 1 := by
  simp only [mehlerFourierPhase, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, Real.exp_zero]

lemma mehlerFourierPhase_add (w v u : ℝ) :
    mehlerFourierPhase w (v + u) = mehlerFourierPhase w v * mehlerFourierPhase w u := by
  rw [mehlerFourierPhase, mehlerFourierPhase, mehlerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma integral_sech_shift_phase (w u : ℝ) :
    (∫ v : ℝ, mehlerFourierPhase w v * (Real.cosh (v - u) : ℂ)⁻¹) =
      mehlerFourierPhase w u * ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun v => mehlerFourierPhase w v * (Real.cosh (v - u) : ℂ)⁻¹
  have ht := integral_add_right_eq_self F u (μ := (volume : Measure ℝ))
  have he (v : ℝ) : F (v + u) = mehlerFourierPhase w u *
      (mehlerFourierPhase w v * (Real.cosh v : ℂ)⁻¹) := by
    simp only [F, mehlerFourierPhase_add, add_sub_cancel_right]
    ring
  simp_rw [he] at ht
  rw [integral_const_mul] at ht
  change mehlerFourierPhase w u * (∫ v : ℝ, mehlerFourierPhase w v * (Real.cosh v : ℂ)⁻¹) = _ at ht
  have hb : (∫ v : ℝ, mehlerFourierPhase w v * (Real.cosh v : ℂ)⁻¹) =
      ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) := (sech_fourier_integral w).2
  rw [hb] at ht
  exact ht.symm

def mehlerSechJoint (A : ℝ) (vθ : ℝ × ℝ) : ℂ :=
  (Real.cosh (vθ.1 - mehlerAngleHeight A vθ.2) : ℂ)⁻¹ * (mehlerAngleWeight A vθ.2 : ℂ)

lemma continuous_mehlerSechJoint (A : ℝ) : Continuous (mehlerSechJoint A) := by
  have hh : Continuous (fun vθ : ℝ × ℝ => vθ.1 - mehlerAngleHeight A vθ.2) :=
    continuous_fst.sub ((continuous_mehlerAngleHeight A).comp continuous_snd)
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cosh.comp hh)).inv₀
    (fun vθ => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')).mul
      (Complex.continuous_ofReal.comp ((continuous_mehlerAngleWeight A).comp continuous_snd))

lemma integrable_mehlerSechJoint (A : ℝ) :
    Integrable (mehlerSechJoint A) (volume.prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hm := (continuous_mehlerSechJoint A).aestronglyMeasurable
    (μ := volume.prod (volume.restrict (Ioc (0 : ℝ) Real.pi)))
  apply (integrable_prod_iff' hm).mpr
  constructor
  · apply Eventually.of_forall
    intro θ
    change Integrable (fun v : ℝ => (Real.cosh (v - mehlerAngleHeight A θ) : ℂ)⁻¹ *
      (mehlerAngleWeight A θ : ℂ))
    exact (integrable_sech_complex.comp_sub_right (mehlerAngleHeight A θ)).mul_const _
  · have he (θ : ℝ) : (∫ v : ℝ, ‖mehlerSechJoint A (v, θ)‖) =
        (∫ v : ℝ, ‖(Real.cosh v : ℂ)⁻¹‖) * ‖(mehlerAngleWeight A θ : ℂ)‖ := by
      simp only [mehlerSechJoint, norm_mul]
      rw [integral_mul_const]
      have ht := integral_add_right_eq_self (fun v : ℝ => ‖(Real.cosh v : ℂ)⁻¹‖)
        (-mehlerAngleHeight A θ) (μ := (volume : Measure ℝ))
      simpa only [sub_eq_add_neg] using congrArg (fun z : ℝ => z * ‖(mehlerAngleWeight A θ : ℂ)‖) ht
    simp_rw [he]
    exact (((Complex.continuous_ofReal.comp (continuous_mehlerAngleWeight A)).norm).const_mul _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

def mehlerFourierJoint (A w : ℝ) (vθ : ℝ × ℝ) : ℂ :=
  mehlerFourierPhase w vθ.1 * mehlerSechJoint A vθ

lemma integrable_mehlerFourierJoint (A w : ℝ) :
    Integrable (mehlerFourierJoint A w) (volume.prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hp : Continuous (fun vθ : ℝ × ℝ => mehlerFourierPhase w vθ.1) := by
    unfold mehlerFourierPhase
    fun_prop
  have hc : Continuous (mehlerFourierJoint A w) := hp.mul (continuous_mehlerSechJoint A)
  apply (integrable_mehlerSechJoint A).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun vθ => by
    rw [mehlerFourierJoint, norm_mul, norm_mehlerFourierPhase, one_mul])

def mehlerRow (A v : ℝ) : ℂ := ((1 / Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) : ℝ) : ℂ)

def mehlerAngularFourier (A w : ℝ) : ℂ :=
  ∫ θ : ℝ in 0..Real.pi, mehlerFourierPhase w (mehlerAngleHeight A θ) * (mehlerAngleWeight A θ : ℂ)

lemma integral_mehlerSechJoint (A v : ℝ) :
    (∫ θ : ℝ in Ioc 0 Real.pi, mehlerSechJoint A (v, θ)) = (Real.pi : ℂ) * mehlerRow A v := by
  have he (θ : ℝ) : mehlerSechJoint A (v, θ) =
      (((1 / Real.cosh (v - mehlerAngleHeight A θ)) * mehlerAngleWeight A θ : ℝ) : ℂ) := by
    simp only [mehlerSechJoint, Complex.ofReal_mul, one_div, Complex.ofReal_inv]
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_ofReal,
    integral_mehlerAngle_sech]
  simp only [mehlerRow, Complex.ofReal_div, Complex.ofReal_one]
  ring

lemma continuous_mehlerRow (A : ℝ) : Continuous (mehlerRow A) := by
  apply Complex.continuous_ofReal.comp
  apply continuous_const.div (by fun_prop)
  intro v
  exact (Real.sqrt_pos.mpr (by positivity : 0 < 1 + A ^ 2 + (Real.sinh v) ^ 2)).ne'

lemma integrable_mehlerRow (A : ℝ) : Integrable (mehlerRow A) := by
  apply ((integrable_mehlerSechJoint A).integral_prod_left.const_mul (Real.pi : ℂ)⁻¹).congr
  apply Eventually.of_forall
  intro v
  dsimp only
  rw [integral_mehlerSechJoint, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

/-- Full-frequency native Mehler identity, including zero frequency. -/
theorem fourier_mehlerRow (A w : ℝ) :
    𝓕 (mehlerRow A) w =
      ((1 / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) * mehlerAngularFourier A w := by
  have hj := integrable_mehlerFourierJoint A w
  have hh := integral_integral_swap (f := fun v θ : ℝ => mehlerFourierJoint A w (v, θ)) hj
  have hl : (∫ v : ℝ, ∫ θ : ℝ in Ioc 0 Real.pi, mehlerFourierJoint A w (v, θ)) =
      (Real.pi : ℂ) * 𝓕 (mehlerRow A) w := by
    simp only [mehlerFourierJoint]
    simp_rw [integral_const_mul, integral_mehlerSechJoint]
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => by simp only [smul_eq_mul, mehlerFourierPhase]; ring)
  have hr : (∫ θ : ℝ in Ioc 0 Real.pi, ∫ v : ℝ, mehlerFourierJoint A w (v, θ)) =
      ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) * mehlerAngularFourier A w := by
    have he (θ : ℝ) : (∫ v : ℝ, mehlerFourierJoint A w (v, θ)) =
        ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) *
          (mehlerFourierPhase w (mehlerAngleHeight A θ) * (mehlerAngleWeight A θ : ℂ)) := by
      simp only [mehlerFourierJoint, mehlerSechJoint, ← mul_assoc]
      rw [integral_mul_const, integral_sech_shift_phase]
      ring
    simp_rw [he]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    rfl
  rw [hl, hr] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hh]
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  ring

end

end Erdos287.KuznetsovRadial
