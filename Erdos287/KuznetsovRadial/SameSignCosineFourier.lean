import Erdos287.KuznetsovRadial.SameSignOrderCosine
import Mathlib.Analysis.Fourier.Inversion

/-! The genuine DI same-sign source is an actual full-line order Fourier transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def cosineHeatProfile {Y : ℝ} (g : LogTest Y) (v : ℝ) : ℂ :=
  physicalCosineSource g (Real.cosh v)

@[fun_prop] lemma continuous_cosineHeatProfile {Y : ℝ} (g : LogTest Y) : Continuous (cosineHeatProfile g) := by
  unfold cosineHeatProfile
  simpa only [physicalDampedCosine_zero] using
    continuous_physicalDampedCosine_cosh g (ε := 0) (by norm_num)

lemma cosineHeatProfile_neg {Y : ℝ} (g : LogTest Y) (v : ℝ) :
    cosineHeatProfile g (-v) = cosineHeatProfile g v := by simp only [cosineHeatProfile, Real.cosh_neg]

lemma norm_cosineHeatProfile_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (v : ℝ) :
    ‖cosineHeatProfile g v‖ ≤ (4 * physicalDensitySecondBudget g) * Real.exp (-|v|) := by
  have hh := norm_orderCosine_integrand_le g hY (ν := 0) (by simp) (ε := 0)
    (v := |v|) (by norm_num) (abs_nonneg v)
  simpa only [zero_mul, Complex.cosh_zero, one_mul, Real.cosh_abs,
    physicalDampedCosine_zero, cosineHeatProfile] using hh

theorem integrable_cosineHeatProfile {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (cosineHeatProfile g) := by
  have hm : IntegrableOn (cosineHeatProfile g) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul
      (4 * physicalDensitySecondBudget g)).mono' (continuous_cosineHeatProfile g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    have hv' : v ≤ 0 := hv
    simpa only [one_mul, abs_of_nonpos hv', neg_neg] using norm_cosineHeatProfile_le g hY v
  have hp : IntegrableOn (cosineHeatProfile g) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
      (4 * physicalDensitySecondBudget g)).mono' (continuous_cosineHeatProfile g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    simpa only [neg_one_mul, abs_of_pos hv'] using norm_cosineHeatProfile_le g hY v
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

lemma integrable_cosineHeat_fourierIntegrand {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (w : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v) := by
  have hc : Continuous (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v) := by fun_prop
  apply (integrable_cosineHeatProfile g hY).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun v => by
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul, le_refl])

theorem cosineHeatProfile_fourier_cosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (w : ℝ) :
    𝓕 (cosineHeatProfile g) w = 2 * realOrderCosineAverage g (Real.pi * w) := by
  let F : ℝ → ℂ := fun v => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v
  have hF : Integrable F := integrable_cosineHeat_fourierIntegrand g hY w
  have hfourier : 𝓕 (cosineHeatProfile g) w = ∫ v : ℝ, F v := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => by
      simp only [F, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  have hneg : (∫ v : ℝ in Ioi 0, F (-v)) = ∫ v : ℝ in Iic 0, F v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 F
  have hpair (v : ℝ) : F v + F (-v) =
      2 * (Complex.cos (((2 * (Real.pi * w) * v : ℝ) : ℂ)) * physicalCosineSource g (Real.cosh v)) := by
    dsimp only [F]
    rw [cosineHeatProfile_neg]
    have hp : (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) =
        -((((2 * (Real.pi * w) * v : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    have hm : (((-2 * Real.pi * w * (-v) : ℝ) : ℂ) * Complex.I) =
        ((((2 * (Real.pi * w) * v : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    rw [hp, hm]
    have hh := exp_pair_eq_two_cos (((2 * (Real.pi * w) * v : ℝ) : ℂ))
    change _ = 2 * (Complex.cos _ * cosineHeatProfile g v)
    linear_combination cosineHeatProfile g v * hh
  rw [hfourier]
  calc
    _ = (∫ v : ℝ in Iic 0, F v) + ∫ v : ℝ in Ioi 0, F v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v : ℝ in Ioi 0, F v + F (-v) := by
      rw [integral_add hF.integrableOn hF.comp_neg.integrableOn, hneg, add_comm]
    _ = _ := by
      simp_rw [hpair]
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

/-- Full genuine order Fourier representation, including the removable real frequency zero. -/
theorem cosineHeatProfile_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (w : ℝ) :
    𝓕 (cosineHeatProfile g) w = -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hF : Continuous (𝓕 (cosineHeatProfile g)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_cosineHeatProfile g hYp)
  have hG : Continuous (fun w : ℝ => -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ)) := by
    exact ((continuous_sameSignTransform_real g hY).comp (continuous_const.mul continuous_id)).neg
  have he : 𝓕 (cosineHeatProfile g) = fun w : ℝ => -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hF hG
    intro w hw
    dsimp only
    have hw' : w ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hw
    rw [cosineHeatProfile_fourier_cosine g hYp,
      sameSignTransform_eq_realOrderCosine_nonzero g hYp (mul_ne_zero Real.pi_ne_zero hw')]
    ring
  exact congrFun he w

end

end Erdos287.KuznetsovRadial
