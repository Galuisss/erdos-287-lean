import Erdos287.KuznetsovRadial.WatsonIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The oscillatory K product satisfies the genuine radial equation. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def watsonFlux (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u * (Complex.I * (watsonA b t : ℂ) * (Real.cosh u : ℂ) *
    BesselTransform.K (2 * ν) (watsonArgument b t u))

lemma watsonC_sq (b t : ℝ) : watsonC b t ^ 2 = 4 * b * watsonA b t := by
  have he : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold watsonC watsonA
  rw [mul_pow, mul_pow, he]
  ring

lemma hasDerivAt_watsonFlux (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    HasDerivAt (watsonFlux ν b t)
      (watsonSecondKernel ν b t u -
        ((watsonA b t : ℂ) ^ 2 + ν ^ 2) * watsonKernel ν b t u) u := by
  have hx : 0 < watsonArgument b t u := by
    unfold watsonArgument watsonC; positivity
  have hW : HasDerivAt (watsonArgument b t)
      (watsonC b t * Real.sinh u) u := (Real.hasDerivAt_cosh u).const_mul _
  have hP : HasDerivAt (watsonPhase b t)
      (watsonPhase b t u * (Complex.I * ((watsonA b t - b : ℝ) : ℂ) *
        (Real.cosh u : ℂ))) u := by
    convert! ((((Real.hasDerivAt_sinh u).const_mul (watsonA b t - b)).ofReal_comp).const_mul
      Complex.I).cexp using 1 <;>
      simp only [watsonPhase, Complex.ofReal_mul] <;> ring
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) hx).scomp u hW
  have h := hP.mul (((Real.hasDerivAt_cosh u).ofReal_comp.const_mul
    (Complex.I * (watsonA b t : ℂ))).mul hK)
  convert! h using 1
  have he := BesselConnection.K_bessel_equation (2 * ν) hx
  have hc : (watsonC b t : ℂ) ^ 2 = 4 * (b : ℂ) * (watsonA b t : ℂ) := by
    exact_mod_cast watsonC_sq b t
  have hu : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq u
  dsimp only [watsonSecondKernel, watsonKernel, watsonArgument] at *
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
    Function.comp_apply, Complex.ofReal_div, Complex.ofReal_ofNat, Pi.mul_apply] at *
  simp only [watsonArgument, Complex.I_sq] at *
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
    (watsonPhase b t u / 4) * he +
    (watsonPhase b t u * (watsonA b t : ℂ) ^ 2 *
      BesselTransform.K (2 * ν) ((watsonC b t) * Real.cosh u)) * hu +
    (watsonPhase b t u * (Real.cosh u : ℂ) ^ 2 / 4 *
      BesselTransform.K (2 * ν) ((watsonC b t) * Real.cosh u)) * hc

lemma watsonFlux_norm_bound (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    ‖watsonFlux ν b t u‖ ≤
      (watsonA b t * watsonBoundConstant (2 * ν) (watsonC b t)) *
        (Real.cosh u * Real.exp (-(watsonC b t / 2) * Real.cosh u)) := by
  have ha : 0 ≤ watsonA b t := by unfold watsonA; positivity
  have hc : 0 < watsonC b t := by unfold watsonC; positivity
  have hk := (nativeK_cosh_uniform_bounds (2 * ν) hc le_rfl u).1
  unfold watsonFlux
  rw [norm_mul, norm_watsonPhase, one_mul]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_pos (Real.cosh_pos u), one_mul]
  calc
    _ ≤ (watsonA b t * Real.cosh u) *
        (watsonBoundConstant (2 * ν) (watsonC b t) *
          Real.exp (-(watsonC b t / 2) * Real.cosh u)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

lemma watsonFlux_tendsto_zero (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Tendsto (watsonFlux ν b t) atBot (𝓝 0) ∧
      Tendsto (watsonFlux ν b t) atTop (𝓝 0) := by
  have hc : 0 < watsonC b t / 2 := by unfold watsonC; positivity
  have hbase : Tendsto (fun x : ℝ => x * Real.exp (-(watsonC b t / 2) * x))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (watsonC b t / 2) hc
  have hcoshbot : Tendsto Real.cosh atBot atTop := by
    simpa only [Function.comp_def, Real.cosh_neg] using
      BesselTransform.tendsto_cosh_atTop_local.comp tendsto_neg_atBot_atTop
  have htop := (hbase.comp BesselTransform.tendsto_cosh_atTop_local).const_mul
    (watsonA b t * watsonBoundConstant (2 * ν) (watsonC b t))
  have hbot := (hbase.comp hcoshbot).const_mul
    (watsonA b t * watsonBoundConstant (2 * ν) (watsonC b t))
  simp only [mul_zero] at htop hbot
  exact ⟨squeeze_zero_norm' (Eventually.of_forall (watsonFlux_norm_bound ν hb t)) hbot,
    squeeze_zero_norm' (Eventually.of_forall (watsonFlux_norm_bound ν hb t)) htop⟩

/-- The actual integrated oscillatory kernel solves the logarithmic Bessel equation. -/
theorem watsonIntegral_ODE (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    watsonSecondIntegral ν b t =
      ((watsonA b t : ℂ) ^ 2 + ν ^ 2) * watsonIntegral ν b t := by
  obtain ⟨h0, _, h2⟩ := watson_kernels_integrable ν hb t
  obtain ⟨hbot, htop⟩ := watsonFlux_tendsto_zero ν hb t
  have hi := integral_of_hasDerivAt_of_tendsto (hasDerivAt_watsonFlux ν hb t)
    (h2.sub (h0.const_mul ((watsonA b t : ℂ) ^ 2 + ν ^ 2))) hbot htop
  rw [integral_sub h2 (h0.const_mul _), integral_const_mul, sub_self] at hi
  exact sub_eq_zero.mp hi

theorem hasDerivAt_watsonFirstIntegral_ODE (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (watsonFirstIntegral ν b)
      (((watsonA b t : ℂ) ^ 2 + ν ^ 2) * watsonIntegral ν b t) t := by
  rw [← watsonIntegral_ODE ν hb t]
  exact hasDerivAt_watsonFirstIntegral ν hb t

end

end Erdos287.KuznetsovRadial
