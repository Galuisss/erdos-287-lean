import Erdos287.SpectralKernel.Derivatives
import Erdos287.BesselTransform.KODE

/-! The genuine real-order K integral satisfies the modified Bessel differential equation. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def boundary (r x v : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh v) *
    (r * Real.sinh (r * v) + x * Real.sinh v * Real.cosh (r * v))

def equationIntegrand (r x v : ℝ) : ℝ :=
  r ^ 2 * integrand r x v -
    (x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v - x ^ 2 * integrand r x v)

lemma hasDerivAt_boundary (r x v : ℝ) : HasDerivAt (boundary r x) (equationIntegrand r x v) v := by
  have hE := ((Real.hasDerivAt_cosh v).const_mul (-x)).exp
  have hS := (Real.hasDerivAt_sinh (r * v)).comp v ((hasDerivAt_id v).const_mul r)
  have hC := (Real.hasDerivAt_cosh (r * v)).comp v ((hasDerivAt_id v).const_mul r)
  have hB := (hS.const_mul r).add (((Real.hasDerivAt_sinh v).mul hC).const_mul x)
  convert! hE.mul hB using 1
  · funext s
    simp only [boundary, id_eq, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    congr 2 <;> ring
  · simp only [equationIntegrand, integrand, firstIntegrand, secondIntegrand, id_eq,
      mul_one, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    rw [Real.cosh_sq]
    ring

lemma boundary_abs_le {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) (v : ℝ) :
    |boundary r x v| ≤ (r * Real.cosh v + x * Real.cosh v ^ 2) * Real.exp (-x * Real.cosh v) := by
  have hc : Real.cosh (r * v) ≤ Real.cosh v := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hr]
    exact mul_le_of_le_one_left (abs_nonneg v) hr'
  have hS := (BesselTransform.abs_sinh_le_cosh (r * v)).trans hc
  have hV := BesselTransform.abs_sinh_le_cosh v
  have hs : |r * Real.sinh (r * v) + x * Real.sinh v * Real.cosh (r * v)| ≤
      r * Real.cosh v + x * Real.cosh v ^ 2 := by
    calc
      _ ≤ |r * Real.sinh (r * v)| + |x * Real.sinh v * Real.cosh (r * v)| := abs_add_le _ _
      _ = r * |Real.sinh (r * v)| + x * |Real.sinh v| * Real.cosh (r * v) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos hx,
          abs_of_pos (Real.cosh_pos _)]
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hS hr
        have h2 := mul_le_mul hV hc (Real.cosh_pos _).le (Real.cosh_pos _).le
        have h3 := mul_le_mul_of_nonneg_left h2 hx.le
        nlinarith only [h1, h3]
  rw [boundary, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

lemma tendsto_boundary_atTop {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) :
    Tendsto (boundary r x) atTop (𝓝 0) := by
  have hu : Tendsto (fun v : ℝ => x * Real.cosh v) atTop atTop :=
    Tendsto.const_mul_atTop hx BesselTransform.tendsto_cosh_atTop_local
  have h1 : Tendsto (fun v : ℝ => Real.cosh v * Real.exp (-x * Real.cosh v)) atTop (𝓝 0) := by
    convert! ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul x⁻¹ using 1
    · funext v
      simp only [Function.comp_apply, pow_one]
      field_simp
    · simp
  have h2 : Tendsto (fun v : ℝ => Real.cosh v ^ 2 * Real.exp (-x * Real.cosh v)) atTop (𝓝 0) := by
    convert! ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul (x⁻¹ ^ 2) using 1
    · funext v
      simp only [Function.comp_apply]
      field_simp
    · simp
  have hmajor : Tendsto (fun v : ℝ =>
      (r * Real.cosh v + x * Real.cosh v ^ 2) * Real.exp (-x * Real.cosh v)) atTop (𝓝 0) := by
    convert! (h1.const_mul r).add (h2.const_mul x) using 1
    · funext v
      ring
    · simp
  apply squeeze_zero_norm (fun v => ?_) hmajor
  simpa only [Real.norm_eq_abs] using boundary_abs_le hr hr' hx v

lemma integrable_equationIntegrand {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    IntegrableOn (equationIntegrand r x) (Ici 0) :=
  ((integrable_integrand r hx).const_mul (r ^ 2)).sub
    ((((integrable_secondIntegrand hr hx).const_mul (x ^ 2)).add
      ((integrable_firstIntegrand hr hx).const_mul x)).sub
      ((integrable_integrand r hx).const_mul (x ^ 2)))

theorem K_bessel_equation {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) :
    x ^ 2 * secondDerivative r x + x * firstDerivative r x - (x ^ 2 + r ^ 2) * K r x = 0 := by
  have h0 := integrable_integrand r hx
  have h1 := integrable_firstIntegrand hr hx
  have h2 := integrable_secondIntegrand hr hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun v _ => hasDerivAt_boundary r x v)
    ((integrable_equationIntegrand hr hx).mono_set Ioi_subset_Ici_self)
    (tendsto_boundary_atTop hr hr' hx)
  simp only [boundary, Real.cosh_zero, mul_zero, Real.sinh_zero, mul_one, zero_mul,
    add_zero, sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  have hAdd : Integrable (fun v => x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v)
      (volume.restrict (Ici 0)) := by
    convert! (h2.const_mul (x ^ 2)).add (h1.const_mul x) using 1
  have hSub : Integrable (fun v =>
      x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v - x ^ 2 * integrand r x v)
      (volume.restrict (Ici 0)) := by
    convert! hAdd.sub (h0.const_mul (x ^ 2)) using 1
  change (∫ v in Ici (0 : ℝ), r ^ 2 * integrand r x v -
    (x ^ 2 * secondIntegrand r x v + x * firstIntegrand r x v - x ^ 2 * integrand r x v)) = 0 at h
  rw [integral_sub (h0.const_mul (r ^ 2)) hSub,
    integral_sub hAdd (h0.const_mul (x ^ 2)), integral_add (h2.const_mul (x ^ 2)) (h1.const_mul x),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change r ^ 2 * K r x - (x ^ 2 * secondDerivative r x + x * firstDerivative r x - x ^ 2 * K r x) = 0 at h
  nlinarith

def logK (r u : ℝ) : ℝ := K r (Real.exp u)
def logKDerivative (r u : ℝ) : ℝ := Real.exp u * firstDerivative r (Real.exp u)

theorem hasDerivAt_logK {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    HasDerivAt (logK r) (logKDerivative r u) u := by
  convert! (hasDerivAt_K hr (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u) using 1
  dsimp [logKDerivative]
  ring

theorem hasDerivAt_logKDerivative {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (u : ℝ) :
    HasDerivAt (logKDerivative r) ((Real.exp u ^ 2 + r ^ 2) * logK r u) u := by
  have h := (Real.hasDerivAt_exp u).mul
    ((hasDerivAt_firstDerivative hr (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u))
  change HasDerivAt (fun s : ℝ => Real.exp s * firstDerivative r (Real.exp s)) _ u
  convert! h using 1
  have hODE := K_bessel_equation hr hr' (Real.exp_pos u)
  dsimp [logK]
  nlinarith

end

end Erdos287.SpectralKernel
