import Erdos287.KuznetsovRadial.SameSignAngular
import Erdos287.KuznetsovRadial.SameSignAngularRational

/-! The actual native J₀ Laplace transform, with its angular product-measure Fubini proof. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma norm_cos_ofReal_le_one (y : ℝ) : ‖Complex.cos (y : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one y

lemma integrable_laplace_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.exp (-a * x) : ℂ) * Complex.cos (((b * x : ℝ) : ℂ))) (Ioi 0) := by
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hc : Continuous (fun x : ℝ => (Real.exp (-a * x) : ℂ) * Complex.cos (((b * x : ℝ) : ℂ))) := by fun_prop
  apply he.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_cos_ofReal_le_one _))

theorem integral_laplace_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ in Ioi 0, (Real.exp (-a * x) : ℂ) * Complex.cos (((b * x : ℝ) : ℂ))) =
      ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  let z₁ : ℂ := -(a : ℂ) + (b : ℂ) * Complex.I
  let z₂ : ℂ := -(a : ℂ) - (b : ℂ) * Complex.I
  have hz₁ : z₁.re < 0 := by simpa only [z₁, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero] using neg_neg_of_pos ha
  have hz₂ : z₂.re < 0 := by simpa only [z₂, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero] using neg_neg_of_pos ha
  have hpair (x : ℝ) : (Real.exp (-a * x) : ℂ) * Complex.cos (((b * x : ℝ) : ℂ)) =
      (Complex.exp (z₁ * (x : ℂ)) + Complex.exp (z₂ * (x : ℂ))) / 2 := by
    have h₁ : z₁ * (x : ℂ) = (((-a * x : ℝ) : ℂ)) + (((b * x : ℝ) : ℂ)) * Complex.I := by
      dsimp only [z₁]; push_cast; ring
    have h₂ : z₂ * (x : ℂ) = (((-a * x : ℝ) : ℂ)) + -(((b * x : ℝ) : ℂ)) * Complex.I := by
      dsimp only [z₂]; push_cast; ring
    rw [h₁, h₂, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
    have hc := Complex.two_cos (((b * x : ℝ) : ℂ))
    linear_combination (Real.exp (-a * x) : ℂ) / 2 * hc
  simp_rw [hpair]
  change (∫ x : ℝ in Ioi 0, (Complex.exp (z₁ * (x : ℂ)) + Complex.exp (z₂ * (x : ℂ))) * (2 : ℂ)⁻¹) = _
  rw [integral_mul_const, integral_add
    (integrableOn_exp_mul_complex_Ioi hz₁ 0) (integrableOn_exp_mul_complex_Ioi hz₂ 0),
    integral_exp_mul_complex_Ioi hz₁, integral_exp_mul_complex_Ioi hz₂]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hn₁ : z₁ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz₁; exact lt_irrefl _ hz₁
  have hn₂ : z₂ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz₂; exact lt_irrefl _ hz₂
  have hden : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hdenC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  push_cast
  field_simp [hn₁, hn₂, hdenC]
  simp only [z₁, z₂]
  ring_nf <;> simp only [Complex.I_sq] <;> ring

def laplaceJ0Angular (a q : ℝ) (xθ : ℝ × ℝ) : ℂ :=
  (Real.exp (-a * xθ.1) : ℂ) * Complex.cos (((q * xθ.1 * Real.cos xθ.2 : ℝ) : ℂ))

lemma integrable_laplaceJ0Angular {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Integrable (laplaceJ0Angular a q)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hc : Continuous (laplaceJ0Angular a q) := by unfold laplaceJ0Angular; fun_prop
  have hconst : IntegrableOn (fun _θ : ℝ => (1 : ℝ)) (Ioc 0 Real.pi) := integrableOn_const (by simp)
  apply (he.mul_prod hconst).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun xθ => by
    change ‖laplaceJ0Angular a q xθ‖ ≤ Real.exp (-a * xθ.1) * 1
    rw [laplaceJ0Angular, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_cos_ofReal_le_one _))

/-- The genuine native J₀ Laplace kernel, for every real Hankel frequency. -/
theorem integral_laplace_nativeJNat_zero {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (∫ x : ℝ in Ioi 0, (Real.exp (-a * x) : ℂ) * nativeJNat 0 (((q * x : ℝ) : ℂ))) =
      ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) := by
  have hj := integrable_laplaceJ0Angular ha q
  have hh := integral_integral_swap (f := fun x θ : ℝ => laplaceJ0Angular a q (x, θ)) hj
  have hleft : (∫ x : ℝ in Ioi 0, ∫ θ : ℝ in Ioc 0 Real.pi, laplaceJ0Angular a q (x, θ)) =
      (Real.pi : ℂ) * ∫ x : ℝ in Ioi 0,
        (Real.exp (-a * x) : ℂ) * nativeJNat 0 (((q * x : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only [laplaceJ0Angular]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have harg (θ : ℝ) : (((q * x * Real.cos θ : ℝ) : ℂ)) = (((q * x : ℝ) : ℂ)) * (Real.cos θ : ℂ) := by push_cast; rfl
    simp_rw [harg]
    rw [integral_cos_cos_eq_nativeJNat_zero]
    ring
  have hright : (∫ θ : ℝ in Ioc 0 Real.pi, ∫ x : ℝ in Ioi 0, laplaceJ0Angular a q (x, θ)) =
      ((Real.pi / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) := by
    have he (θ : ℝ) : (∫ x : ℝ in Ioi 0, laplaceJ0Angular a q (x, θ)) =
        ((a / (a ^ 2 + q ^ 2 * (Real.cos θ) ^ 2) : ℝ) : ℂ) := by
      have hh := integral_laplace_cos ha (q * Real.cos θ)
      convert hh using 1
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        dsimp only [laplaceJ0Angular]
        rw [show q * x * Real.cos θ = q * Real.cos θ * x by ring]
      · congr 2
        ring
    simp_rw [he]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_ofReal,
      integral_angular_laplace_cos ha q]
  rw [hleft, hright] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hh]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
