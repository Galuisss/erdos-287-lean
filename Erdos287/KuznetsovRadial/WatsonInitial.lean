import Erdos287.KuznetsovRadial.WatsonODE

/-! The two actual Cauchy data of the oscillatory K product integral. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private lemma doubledFirst_bound (ν : ℂ) {b x : ℝ} (hb : 0 < b) (hbx : b / 2 ≤ x)
    (u : ℝ) :
    ‖(2 * Real.cosh u : ℂ) * BesselConnection.firstDerivative (2 * ν) (2 * x * Real.cosh u)‖ ≤
      (2 * watsonBoundConstant (2 * ν) b) * watsonEnvelope b u := by
  have h := (nativeK_cosh_uniform_bounds (2 * ν) hb (by linarith : b ≤ 2 * x) u).2.1
  have hcosh : Real.cosh u ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
  calc
    _ = (2 * Real.cosh u) * ‖BesselConnection.firstDerivative (2 * ν) (2 * x * Real.cosh u)‖ := by
      rw [norm_mul]
      norm_cast
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (2 * Real.cosh u) * (watsonBoundConstant (2 * ν) b *
        Real.exp (-(b / 2) * Real.cosh u)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (2 * watsonBoundConstant (2 * ν) b) * watsonEnvelope b u := by
      unfold watsonEnvelope
      nlinarith [mul_le_mul_of_nonneg_right hcosh
        (mul_nonneg (watsonBoundConstant_pos (2 * ν) hb).le
          (Real.exp_pos (-(b / 2) * Real.cosh u)).le)]

theorem integrable_K_double_cosh_derivative (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ => (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) := by
  have hcont := (continuous_KFirst_cosh (2 * ν) (mul_pos (by norm_num : (0 : ℝ) < 2) hb))
  apply ((integrable_watsonEnvelope hb).const_mul
    (2 * watsonBoundConstant (2 * ν) b)).mono' (by fun_prop)
  exact Eventually.of_forall (doubledFirst_bound ν hb (by linarith))

theorem hasDerivAt_integral_K_double_cosh (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x : ℝ => ∫ u : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh u))
      (∫ u : ℝ, (2 * Real.cosh u : ℂ) *
        BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) b := by
  have hn : Icc (b / 2) (2 * b) ∈ 𝓝 b := Icc_mem_nhds (by linarith) (by linarith)
  have hcont := continuous_KFirst_cosh (2 * ν) (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => BesselTransform.K (2 * ν) (2 * x * Real.cosh u))
    (F' := fun x u => (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * x * Real.cosh u)) hn
    (by
      filter_upwards [hn] with x hx
      exact (continuous_K_cosh (2 * ν) (by linarith [hx.1] : 0 < 2 * x)).aestronglyMeasurable)
    (integrable_K_double_cosh ν hb) (by fun_prop)
    (Eventually.of_forall (fun u x hx => doubledFirst_bound ν hb hx.1 u))
    ((integrable_watsonEnvelope hb).const_mul (2 * watsonBoundConstant (2 * ν) b))
    (Eventually.of_forall (fun u x hx => by
      have hx0 : 0 < 2 * x * Real.cosh u := mul_pos (by linarith [hx.1]) (Real.cosh_pos u)
      convert! (BesselConnection.hasDerivAt_K (2 * ν) hx0).scomp x
        (((hasDerivAt_id x).const_mul 2).mul_const (Real.cosh u)) using 1 <;>
        simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] <;> ring))).2

theorem integral_K_double_cosh_derivative (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ, (2 * Real.cosh u : ℂ) *
      BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u)) =
        2 * BesselTransform.K ν b * BesselConnection.firstDerivative ν b := by
  have heq : (fun x : ℝ => BesselTransform.K ν x * BesselTransform.K ν x) =ᶠ[𝓝 b]
      (fun x : ℝ => ∫ u : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh u)) := by
    filter_upwards [eventually_gt_nhds hb] with x hx
    exact K_mul_self_eq_integral_double_cosh ν hx
  have hK := BesselConnection.hasDerivAt_K ν hb
  have h := ((hasDerivAt_integral_K_double_cosh ν hb).congr_of_eventuallyEq heq).unique
    (hK.mul hK)
  simpa only [show BesselConnection.firstDerivative ν b * BesselTransform.K ν b +
      BesselTransform.K ν b * BesselConnection.firstDerivative ν b =
      2 * BesselTransform.K ν b * BesselConnection.firstDerivative ν b by ring] using h

theorem watsonIntegral_zero (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    watsonIntegral ν b 0 = BesselTransform.K ν b * BesselTransform.K ν b := by
  simp only [watsonIntegral, watsonKernel, watsonPhase, watsonA, watsonArgument, watsonC,
    Real.exp_zero, mul_one, sub_self, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, zero_div]
  exact (K_mul_self_eq_integral_double_cosh ν hb).symm

theorem watsonFirstIntegral_zero (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    watsonFirstIntegral ν b 0 =
      (b : ℂ) * BesselTransform.K ν b * BesselConnection.firstDerivative ν b := by
  let even : ℝ → ℂ := fun u => ((b : ℂ) / 2) * ((2 * Real.cosh u : ℂ) *
    BesselConnection.firstDerivative (2 * ν) (2 * b * Real.cosh u))
  let odd : ℝ → ℂ := fun u => Complex.I * (b : ℂ) * (Real.sinh u : ℂ) *
    BesselTransform.K (2 * ν) (2 * b * Real.cosh u)
  have he : Integrable even := (integrable_K_double_cosh_derivative ν hb).const_mul _
  have heq : watsonFirstKernel ν b 0 = fun u => even u + odd u := by
    ext u
    simp only [watsonFirstKernel, watsonPhase, watsonA, watsonArgument, watsonC,
      Real.exp_zero, mul_one, sub_self, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, zero_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      even, odd]
    ring
  have ho : Integrable odd := by
    convert! (watson_kernels_integrable ν hb 0).2.1.sub he using 1
    ext u
    rw [heq]
    simp only [Pi.sub_apply]
    ring
  have hoddneg (u : ℝ) : odd (-u) = -odd u := by
    dsimp only [odd]
    rw [Real.sinh_neg, Real.cosh_neg, Complex.ofReal_neg]
    ring
  have hodd : (∫ u : ℝ, odd u) = 0 := by
    have h := integral_neg_eq_self odd volume
    simp_rw [hoddneg] at h
    rw [integral_neg] at h
    linear_combination -h / 2
  rw [watsonFirstIntegral, heq, integral_add he ho, hodd, add_zero]
  dsimp only [even]
  rw [integral_const_mul, integral_K_double_cosh_derivative ν hb]
  ring

end

end Erdos287.KuznetsovRadial
