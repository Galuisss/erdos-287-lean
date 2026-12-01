import Erdos287.BesselTransform.KBasic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Schläfli's integral for the genuine modified Bessel function. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

open BesselTransform

/-- The exponential integrand over the entire real line. -/
def wholeIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.exp (ν * (v : ℂ))

lemma wholeIntegrand_pair (ν : ℂ) (x v : ℝ) :
    wholeIntegrand ν x v + wholeIntegrand ν x (-v) = 2 * kIntegrand ν x v := by
  simp only [wholeIntegrand, kIntegrand, Real.cosh_neg, Complex.ofReal_neg,
    mul_neg, Complex.cosh]
  ring

lemma norm_wholeIntegrand_le (ν : ℂ) (x v : ℝ) :
    ‖wholeIntegrand ν x v‖ ≤ 2 * SpectralKernel.integrand ν.re x v := by
  simp only [wholeIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, SpectralKernel.integrand]
  have h : Real.exp (ν.re * v) ≤ 2 * Real.cosh (ν.re * v) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(ν.re * v))]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-x * Real.cosh v)).le]

lemma integrable_real_whole_majorant (r : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (SpectralKernel.integrand r x) := by
  have hp := SpectralKernel.integrable_integrand r hx
  have hn : IntegrableOn (SpectralKernel.integrand r x) (Iic 0) := by
    convert! hp.comp_neg using 1
    · funext v
      simp only [SpectralKernel.integrand, Real.cosh_neg, mul_neg]
    · ext v
      simp
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hn, hp⟩

/-- Absolute convergence on the whole line, for every complex order. -/
theorem integrable_wholeIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (wholeIntegrand ν x) := by
  apply ((integrable_real_whole_majorant ν.re hx).const_mul 2).mono'
    (by unfold wholeIntegrand; fun_prop)
  exact Eventually.of_forall (norm_wholeIntegrand_le ν x)

/-- The usual half-line integral has exactly half the whole-line normalization. -/
theorem integral_wholeIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ v : ℝ, wholeIntegrand ν x v) = 2 * K ν x := by
  have hF := integrable_wholeIntegrand ν hx
  have hn : (∫ v in Ioi (0 : ℝ), wholeIntegrand ν x (-v)) =
      ∫ v in Iic (0 : ℝ), wholeIntegrand ν x v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (wholeIntegrand ν x)
  calc
    _ = (∫ v in Iic (0 : ℝ), wholeIntegrand ν x v) +
        ∫ v in Ioi (0 : ℝ), wholeIntegrand ν x v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v in Ioi (0 : ℝ), wholeIntegrand ν x v + wholeIntegrand ν x (-v) := by
      rw [integral_add hF.integrableOn hF.comp_neg.integrableOn, hn, add_comm]
    _ = ∫ v in Ioi (0 : ℝ), 2 * kIntegrand ν x v := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      exact wholeIntegrand_pair ν x v
    _ = _ := by
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

/-- Schläfli's integrand after the substitution `t = exp v`. -/
def schlafliIntegrand (ν : ℂ) (x t : ℝ) : ℂ :=
  (Real.exp (-(x / 2) * (t + t⁻¹)) : ℂ) * (t : ℂ) ^ (ν - 1)

lemma exp_smul_schlafliIntegrand (ν : ℂ) (x v : ℝ) :
    Real.exp v • schlafliIntegrand ν x (Real.exp v) = wholeIntegrand ν x v := by
  have he : (Real.exp v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)
  have hpow : (Real.exp v : ℂ) ^ (ν - 1) =
      Complex.exp ((v : ℂ) * (ν - 1)) := by
    rw [Complex.cpow_def_of_ne_zero he, ← Complex.ofReal_log (Real.exp_pos v).le,
      Real.log_exp]
  have hcosh : -(x / 2) * (Real.exp v + (Real.exp v)⁻¹) = -x * Real.cosh v := by
    rw [Real.cosh_eq, Real.exp_neg]
    ring
  simp only [schlafliIntegrand, hcosh, hpow, wholeIntegrand, Algebra.smul_def]
  have hexp : (Real.exp v : ℂ) * Complex.exp ((v : ℂ) * (ν - 1)) =
      Complex.exp (ν * (v : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (Real.exp (-x * Real.cosh v) : ℂ) * hexp

/-- Schläfli's positive-line integral converges for every order when `x > 0`. -/
theorem integrable_schlafliIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (schlafliIntegrand ν x) (Ioi 0) := by
  rw [← integrable_comp_exp]
  simpa only [exp_smul_schlafliIntegrand] using integrable_wholeIntegrand ν hx

/-- Schläfli's representation, derived from the actual defining K integral. -/
theorem integral_schlafliIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), schlafliIntegrand ν x t) = 2 * K ν x := by
  rw [← integral_comp_exp]
  simpa only [exp_smul_schlafliIntegrand] using integral_wholeIntegrand ν hx

/-- The scaled Euler integrand used to read off the Gamma coefficient at zero. -/
def scaledIntegrand (ν : ℂ) (x u : ℝ) : ℂ :=
  (Real.exp (-u - (x / 2) ^ 2 / u) : ℂ) * (u : ℂ) ^ (ν - 1)

lemma scaledIntegrand_mul {ν : ℂ} {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    scaledIntegrand ν x (x / 2 * t) =
      ((x / 2 : ℝ) : ℂ) ^ (ν - 1) * schlafliIntegrand ν x t := by
  have ha : (x / 2 : ℝ) ≠ 0 := by positivity
  have he : -(x / 2 * t) - (x / 2) ^ 2 / (x / 2 * t) =
      -(x / 2) * (t + t⁻¹) := by field_simp; ring
  simp only [scaledIntegrand, he, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (show 0 ≤ x / 2 by positivity) ht.le,
    schlafliIntegrand]
  ring

/-- The scaled Schläfli integral retains the exact standard K normalization. -/
theorem integral_scaledIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi (0 : ℝ), scaledIntegrand ν x u) =
      2 * ((x / 2 : ℝ) : ℂ) ^ ν * K ν x := by
  have ha : 0 < x / 2 := by positivity
  have hscale := integral_comp_mul_left_Ioi' (scaledIntegrand ν x) 0 ha
  simp only [mul_zero] at hscale
  rw [← hscale]
  calc
    _ = (x / 2) • ∫ t in Ioi (0 : ℝ),
        ((x / 2 : ℝ) : ℂ) ^ (ν - 1) * schlafliIntegrand ν x t := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => scaledIntegrand_mul hx ht)
    _ = _ := by
      rw [integral_const_mul, integral_schlafliIntegrand ν hx, Algebra.smul_def,
        Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one]
      have hc : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      change ((x / 2 : ℝ) : ℂ) * _ = _
      field_simp

/-- Absolute convergence of the scaled Schläfli integral for every complex order. -/
theorem integrable_scaledIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (scaledIntegrand ν x) (Ioi 0) := by
  have ha : 0 < x / 2 := by positivity
  have hm := (integrable_schlafliIntegrand ν hx).const_mul
    (((x / 2 : ℝ) : ℂ) ^ (ν - 1))
  have hsub : IntegrableOn (fun t => scaledIntegrand ν x (x / 2 * t)) (Ioi 0) :=
    IntegrableOn.congr_fun hm (fun t ht => (scaledIntegrand_mul hx ht).symm) measurableSet_Ioi
  simpa only [mul_zero] using
    (integrableOn_Ioi_comp_mul_left_iff (scaledIntegrand ν x) 0 ha).mp hsub

end
end Erdos287.BesselConnection
