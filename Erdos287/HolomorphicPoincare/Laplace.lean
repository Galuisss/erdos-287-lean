module

public import Erdos287.HolomorphicPoincare.StripIntegrability
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact integer Gamma/Laplace integral for a complex parameter in the right half-plane. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def laplaceIntegrand (j : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ j * Complex.exp (-s * t)

lemma laplaceIntegrand_integrable (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (laplaceIntegrand j s) (Ioi (0 : ℝ)) := by
  apply (integrable_norm_iff (by unfold laplaceIntegrand; fun_prop)).mp
  apply (scaled_powerExp_integrable_Ioi j hs).congr_fun _ measurableSet_Ioi
  intro t ht
  simp only [laplaceIntegrand, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul]

lemma laplaceIntegrand_tendsto_zero (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (laplaceIntegrand j s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) s.re hs
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [laplaceIntegrand, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_natCast, neg_mul]

/-- The classical Gamma integral, with every integer order and the full complex Laplace parameter. -/
theorem integral_laplaceIntegrand (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), laplaceIntegrand j s t) = (j.factorial : ℂ) / s ^ (j + 1) := by
  have hsne : s ≠ 0 := by intro he; simpa [he] using hs
  induction j with
  | zero =>
    have hh := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simpa [laplaceIntegrand] using hh
  | succ j ih =>
    have hderiv (t : ℝ) :
        HasDerivAt (laplaceIntegrand (j + 1) s)
          (((j + 1 : ℕ) : ℂ) * laplaceIntegrand j s t - s * laplaceIntegrand (j + 1) s t) t := by
      have hp := (hasDerivAt_id (t : ℂ)).pow (j + 1)
      have he := ((hasDerivAt_id (t : ℂ)).const_mul (-s)).cexp
      have hh := (hp.mul he).comp_ofReal
      convert hh using 1
      · rfl
      · simp only [laplaceIntegrand, Pi.mul_apply, Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one]
        push_cast
        ring
    have hint := ((laplaceIntegrand_integrable j hs).const_mul ((j + 1 : ℕ) : ℂ)).sub
      ((laplaceIntegrand_integrable (j + 1) hs).const_mul s)
    have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hderiv t) hint (laplaceIntegrand_tendsto_zero (j + 1) hs)
    simp only [laplaceIntegrand, Complex.ofReal_zero, zero_pow (by omega : j + 1 ≠ 0),
      mul_zero, Complex.exp_zero, zero_mul, sub_zero] at hh
    change (∫ t in Ioi (0 : ℝ), ((j + 1 : ℕ) : ℂ) * laplaceIntegrand j s t -
      s * laplaceIntegrand (j + 1) s t) = 0 at hh
    rw [integral_sub ((laplaceIntegrand_integrable j hs).const_mul _)
      ((laplaceIntegrand_integrable (j + 1) hs).const_mul _),
      integral_const_mul, integral_const_mul, ih, sub_eq_zero] at hh
    apply mul_left_cancel₀ hsne
    calc
      _ = ((j + 1 : ℕ) : ℂ) * ((j.factorial : ℂ) / s ^ (j + 1)) := hh.symm
      _ = _ := by
        rw [Nat.factorial_succ]
        push_cast
        simp only [pow_succ]
        field_simp

end

end Erdos287.HolomorphicPoincare
