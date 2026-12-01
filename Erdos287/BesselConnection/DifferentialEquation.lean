import Erdos287.BesselConnection.ArgumentDerivatives
import Erdos287.BesselConnection.OrderAnalytic
import Erdos287.BesselTransform.KODE

/-! The modified Bessel equation for the genuine integral at every complex order. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def boundary (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) *
    (ν * Complex.sinh (ν * (v : ℂ)) +
      (x : ℂ) * (Real.sinh v : ℂ) * Complex.cosh (ν * (v : ℂ)))

def equationIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  ν ^ 2 * kIntegrand ν x v -
    ((x : ℂ) ^ 2 * secondIntegrand ν x v +
      (x : ℂ) * firstIntegrand ν x v - (x : ℂ) ^ 2 * kIntegrand ν x v)

lemma hasDerivAt_boundary (ν : ℂ) (x v : ℝ) :
    HasDerivAt (boundary ν x) (equationIntegrand ν x v) v := by
  have hE := (((Real.hasDerivAt_cosh v).const_mul (-x)).exp).ofReal_comp
  have hV := (hasDerivAt_id v).ofReal_comp.const_mul ν
  have hS := (Complex.hasDerivAt_sinh (ν * (v : ℂ))).comp v hV
  have hC := (Complex.hasDerivAt_cosh (ν * (v : ℂ))).comp v hV
  have hB := (hS.const_mul ν).add
    ((((Real.hasDerivAt_sinh v).ofReal_comp).mul hC).const_mul (x : ℂ))
  have hcosh : (Real.cosh v : ℂ) ^ 2 = 1 + (Real.sinh v : ℂ) ^ 2 := by
    exact_mod_cast (Real.cosh_sq v).trans (add_comm _ _)
  convert! hE.mul hB using 1
  · funext s
    simp only [boundary, Function.comp_apply, id_eq, Pi.mul_apply, Pi.add_apply]
    ring
  · simp only [equationIntegrand, firstIntegrand, secondIntegrand, kIntegrand,
      Function.comp_apply, id_eq, Pi.mul_apply, Pi.add_apply,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hcosh]
    ring

lemma norm_boundary_le (ν : ℂ) {x v : ℝ} (hx : 0 < x) (hv : 0 ≤ v) :
    ‖boundary ν x v‖ ≤
      ‖ν‖ * SpectralKernel.integrand |ν.re| x v +
        x * SpectralKernel.integrand (|ν.re| + 1) x v := by
  have hs := norm_sinh_le_real_cosh (ν * (v : ℂ))
  have hc := norm_cosh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← cosh_abs_order ν.re v] at hs hc
  have hvh := abs_sinh_le_cosh v
  have hprod := SpectralKernel.cosh_mul_le_cosh_add hv (mul_nonneg (abs_nonneg ν.re) hv)
  have hprod' : Real.cosh v * Real.cosh (|ν.re| * v) ≤
      Real.cosh ((|ν.re| + 1) * v) := by convert! hprod using 1; congr 1; ring
  have hn1 : ‖ν * Complex.sinh (ν * (v : ℂ))‖ ≤ ‖ν‖ * Real.cosh (|ν.re| * v) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg ν)
  have hn2 : ‖(x : ℂ) * (Real.sinh v : ℂ) * Complex.cosh (ν * (v : ℂ))‖ ≤
      x * Real.cosh ((|ν.re| + 1) * v) := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx.le, Complex.norm_real,
      Real.norm_eq_abs]
    have hm := mul_le_mul hvh hc (norm_nonneg _) (Real.cosh_pos v).le
    exact (by nlinarith only [mul_le_mul_of_nonneg_left (hm.trans hprod') hx.le])
  rw [boundary, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hm := mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hn1 hn2)) (Real.exp_pos (-x * Real.cosh v)).le
  simpa only [SpectralKernel.integrand] using (by convert! hm using 1; ring)

lemma tendsto_real_integrand_atTop (r : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (SpectralKernel.integrand r x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun v : ℝ => x / 8 * v ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul
    (Real.exp (2 * r ^ 2 / x)))
  simp only [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall (SpectralKernel.integrand_nonneg r x)) ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  simpa only [Function.comp_apply, neg_mul] using SpectralKernel.integrand_le_gaussian r hx hv

lemma tendsto_boundary_atTop (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (boundary ν x) atTop (𝓝 0) := by
  have h := ((tendsto_real_integrand_atTop |ν.re| hx).const_mul ‖ν‖).add
    ((tendsto_real_integrand_atTop (|ν.re| + 1) hx).const_mul x)
  simp only [mul_zero, add_zero] at h
  apply squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  exact norm_boundary_le ν hx hv

lemma integrable_equationIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (equationIntegrand ν x) (Ici 0) :=
  ((integrable_kIntegrand ν hx).const_mul (ν ^ 2)).sub
    ((((integrable_secondIntegrand ν hx).const_mul ((x : ℂ) ^ 2)).add
      ((integrable_firstIntegrand ν hx).const_mul (x : ℂ))).sub
      ((integrable_kIntegrand ν hx).const_mul ((x : ℂ) ^ 2)))

/-- The physical K integral solves its standard complex-order differential equation. -/
theorem K_bessel_equation (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * secondDerivative ν x + (x : ℂ) * firstDerivative ν x -
      ((x : ℂ) ^ 2 + ν ^ 2) * K ν x = 0 := by
  have h0 := integrable_kIntegrand ν hx
  have h1 := integrable_firstIntegrand ν hx
  have h2 := integrable_secondIntegrand ν hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun v _ => hasDerivAt_boundary ν x v)
    ((integrable_equationIntegrand ν hx).mono_set Ioi_subset_Ici_self)
    (tendsto_boundary_atTop ν hx)
  simp only [boundary, Real.cosh_zero, Complex.ofReal_zero, mul_zero, Complex.sinh_zero,
    Real.sinh_zero, zero_mul, add_zero, sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  have hAdd : Integrable (fun v => (x : ℂ) ^ 2 * secondIntegrand ν x v +
      (x : ℂ) * firstIntegrand ν x v) (volume.restrict (Ici 0)) := by
    convert! (h2.const_mul ((x : ℂ) ^ 2)).add (h1.const_mul (x : ℂ)) using 1
  have hSub : Integrable (fun v => (x : ℂ) ^ 2 * secondIntegrand ν x v +
      (x : ℂ) * firstIntegrand ν x v - (x : ℂ) ^ 2 * kIntegrand ν x v)
      (volume.restrict (Ici 0)) := by
    convert! hAdd.sub (h0.const_mul ((x : ℂ) ^ 2)) using 1
  change (∫ v in Ici (0 : ℝ), ν ^ 2 * kIntegrand ν x v -
    ((x : ℂ) ^ 2 * secondIntegrand ν x v + (x : ℂ) * firstIntegrand ν x v -
      (x : ℂ) ^ 2 * kIntegrand ν x v)) = 0 at h
  rw [integral_sub (h0.const_mul (ν ^ 2)) hSub,
    integral_sub hAdd (h0.const_mul ((x : ℂ) ^ 2)),
    integral_add (h2.const_mul ((x : ℂ) ^ 2)) (h1.const_mul (x : ℂ)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change ν ^ 2 * K ν x - ((x : ℂ) ^ 2 * secondDerivative ν x +
    (x : ℂ) * firstDerivative ν x - (x : ℂ) ^ 2 * K ν x) = 0 at h
  linear_combination -h

def logK (ν : ℂ) (u : ℝ) : ℂ := K ν (Real.exp u)
def logKDerivative (ν : ℂ) (u : ℝ) : ℂ := (Real.exp u : ℂ) * firstDerivative ν (Real.exp u)

theorem hasDerivAt_logK (ν : ℂ) (u : ℝ) :
    HasDerivAt (logK ν) (logKDerivative ν u) u := by
  convert! (hasDerivAt_K ν (Real.exp_pos u)).scomp u (Real.hasDerivAt_exp u) using 1

theorem hasDerivAt_logKDerivative (ν : ℂ) (u : ℝ) :
    HasDerivAt (logKDerivative ν) (((Real.exp u : ℂ) ^ 2 + ν ^ 2) * logK ν u) u := by
  have h := ((Real.hasDerivAt_exp u).ofReal_comp).mul
    ((hasDerivAt_firstDerivative ν (Real.exp_pos u)).scomp u (Real.hasDerivAt_exp u))
  change HasDerivAt (fun s : ℝ => (Real.exp s : ℂ) * firstDerivative ν (Real.exp s)) _ u
  convert! h using 1
  have hODE := K_bessel_equation ν (Real.exp_pos u)
  simp only [Complex.real_smul, Function.comp_apply] at *
  dsimp only [logK]
  linear_combination -hODE

end
end Erdos287.BesselConnection
