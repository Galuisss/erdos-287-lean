import Erdos287.KuznetsovRadial.KOrderFourier

/-! Actual horizontal heat integrals and their real Cauchy–Riemann derivatives. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kShiftHeat (x θ u : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cosh ((u : ℂ) + (θ : ℂ) * Complex.I))

def kShiftFirstU (x θ u : ℝ) : ℂ :=
  -(x : ℂ) * Complex.sinh ((u : ℂ) + (θ : ℂ) * Complex.I) * kShiftHeat x θ u

def kShiftPhase (t u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))

def kShiftFourierKernel (x θ t u : ℝ) : ℂ := kShiftHeat x θ u * kShiftPhase t u

def kShiftFourierFirst (x θ t u : ℝ) : ℂ :=
  (Complex.I * kShiftFirstU x θ u) * kShiftPhase t u

def kShiftFourier (x θ t : ℝ) : ℂ := ∫ u : ℝ, kShiftFourierKernel x θ t u

lemma cosh_shift_explicit (u θ : ℝ) :
    Complex.cosh ((u : ℂ) + (θ : ℂ) * Complex.I) =
      ((Real.cosh u * Real.cos θ : ℝ) : ℂ) +
        ((Real.sinh u * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

lemma norm_sinh_le_real_cosh (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  simpa only [Complex.norm_exp, Complex.neg_re] using h

lemma norm_kShiftHeat (x θ u : ℝ) :
    ‖kShiftHeat x θ u‖ = Real.exp (-(x * Real.cos θ) * Real.cosh u) := by
  rw [kShiftHeat, Complex.norm_exp, cosh_shift_explicit]
  simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero, Complex.neg_im]
  congr 1
  ring

lemma norm_kShiftPhase (t u : ℝ) : ‖kShiftPhase t u‖ = 1 := by
  simp [kShiftPhase, Complex.norm_exp]

lemma hasDerivAt_kShiftHeat_u (x θ u : ℝ) :
    HasDerivAt (kShiftHeat x θ) (kShiftFirstU x θ u) u := by
  have hArg : HasDerivAt (fun u : ℝ => (u : ℂ) + (θ : ℂ) * Complex.I) 1 u :=
    Complex.ofRealCLM.hasDerivAt.add_const _
  convert! (((Complex.hasDerivAt_cosh ((u : ℂ) + (θ : ℂ) * Complex.I)).comp u hArg).const_mul
    (-(x : ℂ))).cexp using 1
  simp only [kShiftFirstU, kShiftHeat, Function.comp_apply, mul_one]
  ring

lemma hasDerivAt_kShiftHeat_theta (x θ u : ℝ) :
    HasDerivAt (fun θ => kShiftHeat x θ u) (Complex.I * kShiftFirstU x θ u) θ := by
  have hArg : HasDerivAt (fun θ : ℝ => (u : ℂ) + (θ : ℂ) * Complex.I) Complex.I θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (u : ℂ)
  convert! (((Complex.hasDerivAt_cosh ((u : ℂ) + (θ : ℂ) * Complex.I)).comp θ hArg).const_mul
    (-(x : ℂ))).cexp using 1
  simp only [kShiftFirstU, kShiftHeat, Function.comp_apply]
  ring

lemma hasDerivAt_kShiftPhase (t u : ℝ) :
    HasDerivAt (kShiftPhase t) ((-Complex.I * (t : ℂ)) * kShiftPhase t u) u := by
  convert! (Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * (t : ℂ))).cexp using 1
  simp only [kShiftPhase, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
  ring

lemma hasDerivAt_kShiftFourierKernel_u (x θ t u : ℝ) :
    HasDerivAt (kShiftFourierKernel x θ t)
      (kShiftFirstU x θ u * kShiftPhase t u -
        (Complex.I * (t : ℂ)) * kShiftFourierKernel x θ t u) u := by
  convert! (hasDerivAt_kShiftHeat_u x θ u).mul (hasDerivAt_kShiftPhase t u) using 1
  dsimp only [kShiftFourierKernel]
  ring

lemma hasDerivAt_kShiftFourierKernel_theta (x θ t u : ℝ) :
    HasDerivAt (fun θ => kShiftFourierKernel x θ t u) (kShiftFourierFirst x θ t u) θ :=
  (hasDerivAt_kShiftHeat_theta x θ u).mul_const _

theorem kShiftFourier_uniform_bounds {x c θ : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hθ : c ≤ Real.cos θ) (t u : ℝ) :
    ‖kShiftFourierKernel x θ t u‖ ≤ watsonEnvelope (2 * x * c) u ∧
    ‖kShiftFirstU x θ u * kShiftPhase t u‖ ≤ x * watsonEnvelope (2 * x * c) u ∧
    ‖kShiftFourierFirst x θ t u‖ ≤ x * watsonEnvelope (2 * x * c) u := by
  have he : Real.exp (-(x * Real.cos θ) * Real.cosh u) ≤
      Real.exp (-(x * c) * Real.cosh u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hθ hx.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ hx.le) (Real.cosh_pos u).le]
  have hcosh : Real.cosh u ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
  have henvelope : watsonEnvelope (2 * x * c) u =
      Real.cosh u ^ 2 * Real.exp (-(x * c) * Real.cosh u) := by unfold watsonEnvelope; congr 2; ring
  have hsinh : ‖Complex.sinh ((u : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ Real.cosh u := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using
      norm_sinh_le_real_cosh ((u : ℂ) + (θ : ℂ) * Complex.I)
  have hfirst : ‖kShiftFirstU x θ u * kShiftPhase t u‖ ≤
      x * watsonEnvelope (2 * x * c) u := by
    rw [norm_mul, norm_kShiftPhase, mul_one, kShiftFirstU, norm_mul, norm_mul,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, norm_kShiftHeat, henvelope]
    calc
      _ ≤ (x * (Real.cosh u ^ 2)) * Real.exp (-(x * c) * Real.cosh u) := by
        gcongr
        exact hsinh.trans hcosh
      _ = _ := by ring
  refine ⟨?_, hfirst, ?_⟩
  · rw [kShiftFourierKernel, norm_mul, norm_kShiftPhase, mul_one, norm_kShiftHeat, henvelope]
    exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [Real.one_le_cosh u]))
  · simpa only [kShiftFourierFirst, norm_mul, Complex.norm_I, one_mul] using hfirst

theorem kShiftFourier_integrable {x θ : ℝ} (hx : 0 < x) (hθ : 0 < Real.cos θ) (t : ℝ) :
    Integrable (kShiftFourierKernel x θ t) ∧
      Integrable (fun u => kShiftFirstU x θ u * kShiftPhase t u) ∧
      Integrable (kShiftFourierFirst x θ t) := by
  have hi := integrable_watsonEnvelope (show 0 < 2 * x * Real.cos θ by positivity)
  refine ⟨hi.mono' (by unfold kShiftFourierKernel kShiftHeat kShiftPhase; fun_prop)
    (Eventually.of_forall (fun u => (kShiftFourier_uniform_bounds hx hθ le_rfl t u).1)),
    (hi.const_mul x).mono' (by unfold kShiftFirstU kShiftHeat kShiftPhase; fun_prop)
      (Eventually.of_forall (fun u => (kShiftFourier_uniform_bounds hx hθ le_rfl t u).2.1)),
    (hi.const_mul x).mono' (by unfold kShiftFourierFirst kShiftFirstU kShiftHeat kShiftPhase; fun_prop)
      (Eventually.of_forall (fun u => (kShiftFourier_uniform_bounds hx hθ le_rfl t u).2.2))⟩

end

end Erdos287.KuznetsovRadial
