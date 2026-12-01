import Erdos287.KuznetsovRadial.SameSignScaledOrderCosine
import Erdos287.KuznetsovRadial.SameSignSchwartzHeatFourier

/-! Actual native order Fourier representation of compact tests at arbitrary physical dilation. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem fourier_even_eq_cosine {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (he : ∀ u : ℝ, f (-u) = f u) (w : ℝ) :
    𝓕 f w = 2 * ∫ u : ℝ in Ici 0, Complex.cos ((2 * Real.pi * w * u : ℝ) : ℂ) * f u := by
  let F : ℝ → ℂ := fun u => Complex.exp (((-2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) * f u
  have hF : Integrable F := by
    have hFc : Continuous F := by dsimp [F]; fun_prop
    apply hf.norm.mono' hFc.aestronglyMeasurable
    exact Eventually.of_forall (fun u => by
      simp only [F, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
        Real.exp_zero, one_mul, le_refl])
  have hFT : 𝓕 f w = ∫ u : ℝ, F u := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      simp only [F, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  rw [hFT, integral_eq_positive_pair hF]
  have hp (u : ℝ) : F u + F (-u) =
      2 * (Complex.cos ((2 * Real.pi * w * u : ℝ) : ℂ) * f u) := by
    dsimp only [F]
    rw [he]
    have hpos : (((-2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) =
        -((((2 * Real.pi * w * u : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    have hneg : (((-2 * Real.pi * w * (-u) : ℝ) : ℂ) * Complex.I) =
        ((((2 * Real.pi * w * u : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    rw [hpos, hneg]
    linear_combination f u * exp_pair_eq_two_cos (((2 * Real.pi * w * u : ℝ) : ℂ))
  simp_rw [hp]
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi]

def dilatedCosineSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (positiveScaleEquiv a ha) (physicalCosineSchwartz g hY)

lemma dilatedCosineSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (q : ℝ) :
    dilatedCosineSchwartz g hY a ha q = physicalCosineSource g (a * q) := by
  change physicalCosineSchwartz g hY (positiveScaleEquiv a ha q) = _
  rw [positiveScaleEquiv_apply, physicalCosineSchwartz_apply]

lemma dilatedCosineSchwartz_deriv {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) :
    SchwartzMap.derivCLM ℂ ℂ (dilatedCosineSchwartz g hY a ha) =
      dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a ha := by
  ext q
  rw [SchwartzMap.derivCLM_apply]
  have he : (dilatedCosineSchwartz g hY a ha : ℝ → ℂ) = dilatedCosineSource g a :=
    funext (dilatedCosineSchwartz_apply g hY a ha)
  rw [he, (hasDerivAt_dilatedCosineSource g hY a q).deriv,
    dilatedSchwartzDerivative_apply, physicalCosineDerivativeSchwartz_apply, Complex.real_smul]

/-- The actual shifted physical test has its native order Fourier representation away from zero. -/
theorem dilatedCosineSchwartz_heat_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (schwartzCoshVector (dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha))) w =
      -sameSignTransform (dilatedPhysical g a) ((Real.pi * w : ℝ) : ℂ) := by
  let F := dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)
  have he : ∀ u : ℝ, schwartzCoshVector F (-u) = schwartzCoshVector F u := by
    intro u
    simp only [schwartzCoshVector, Real.cosh_neg]
  rw [fourier_even_eq_cosine (integrable_schwartzCoshVector F) (continuous_schwartzCoshVector F) he]
  have ht : Real.pi * w ≠ 0 := mul_ne_zero Real.pi_ne_zero hw
  have hν : 2 * Complex.I * ((Real.pi * w : ℝ) : ℂ) ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * ((Real.pi * w : ℝ) : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * ((Real.pi * w : ℝ) : ℂ) = ((2 * (Real.pi * w) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  rw [sameSignTransform_dilated_eq_orderCosine g hY ha (Complex.ofReal_ne_zero.mpr ht) hν hs]
  simp only [neg_mul, neg_neg]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [schwartzCoshVector, F]
    rw [dilatedCosineSchwartz_apply,
      show (2 * Complex.I * ((Real.pi * w : ℝ) : ℂ)) * (u : ℂ) =
        (((2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cosh_mul_I])

end

end Erdos287.KuznetsovRadial
