import Erdos287.KuznetsovRadial.SameSignHankelProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The genuine J₀ Poisson integral, obtained from its native factorial series. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma integral_sin_even_factorial (n : ℕ) :
    (∫ θ : ℝ in 0..Real.pi, Real.sin θ ^ (2 * n)) =
      Real.pi * ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [he, integral_sin_pow, ih]
    simp only [Real.sin_zero, Real.sin_pi, zero_pow (by omega : 2 * n + 1 ≠ 0),
      zero_mul, sub_self, zero_div, zero_add]
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring

def jZeroPoissonTerm (z : ℂ) (n : ℕ) (θ : ℝ) : ℂ :=
  (-1 : ℂ) ^ n * (z * (Real.sin θ : ℂ)) ^ (2 * n) / ((2 * n).factorial : ℂ)

lemma norm_jZeroPoissonTerm_le (z : ℂ) (n : ℕ) (θ : ℝ) :
    ‖jZeroPoissonTerm z n θ‖ ≤ ‖z‖ ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have hs : ‖((Real.sin θ : ℝ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one θ
  rw [jZeroPoissonTerm, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_mul, Complex.norm_natCast]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg z) hs

lemma integrable_jZeroPoissonTerm (z : ℂ) (n : ℕ) :
    IntegrableOn (jZeroPoissonTerm z n) (Ioc (0 : ℝ) Real.pi) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
  apply Continuous.intervalIntegrable
  unfold jZeroPoissonTerm
  fun_prop

lemma integral_jZeroPoissonTerm (z : ℂ) (n : ℕ) :
    (∫ θ : ℝ in Ioc 0 Real.pi, jZeroPoissonTerm z n θ) =
      (Real.pi : ℂ) * natBesselSeriesTerm 0 n (-(z / 2) ^ 2) := by
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have he : jZeroPoissonTerm z n = fun θ : ℝ =>
      ((-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n).factorial : ℂ)) *
        ((Real.sin θ : ℂ) ^ (2 * n)) := by
    funext θ
    unfold jZeroPoissonTerm
    rw [mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  have hm : (∫ θ : ℝ in 0..Real.pi, (Real.sin θ : ℂ) ^ (2 * n)) =
      (((Real.pi * ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_sin_even_factorial]
  rw [hm]
  have hfact : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (-(z / 2) ^ 2) ^ n = (-1 : ℂ) ^ n * z ^ (2 * n) / (4 : ℂ) ^ n := by
    rw [show -(z / 2) ^ 2 = (-1 : ℂ) * z ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  unfold natBesselSeriesTerm
  simp only [zero_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, hp]
  field_simp
  <;> ring

lemma summable_integral_norm_jZeroPoissonTerm (z : ℂ) :
    Summable (fun n : ℕ => ∫ θ : ℝ in Ioc 0 Real.pi, ‖jZeroPoissonTerm z n θ‖) := by
  have hs := ((Real.summable_pow_div_factorial ‖z‖).comp_injective
    (by intro a b h; change 2 * a = 2 * b at h; omega)).mul_right Real.pi
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ hs
  intro n
  calc
    _ ≤ ∫ _θ : ℝ in Ioc 0 Real.pi, ‖z‖ ^ (2 * n) / ((2 * n).factorial : ℝ) :=
      integral_mono_ae (integrable_jZeroPoissonTerm z n).norm
        (integrableOn_const (by simp [Real.pi_pos.ne']))
          (Eventually.of_forall (norm_jZeroPoissonTerm_le z n))
    _ = _ := by simp [Measure.real, Real.volume_Ioc, Real.pi_pos.le]; ring

/-- Poisson's exact native-J₀ integral, for every complex physical argument. -/
theorem integral_cos_sin_eq_nativeJNat_zero (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.cos (z * (Real.sin θ : ℂ))) =
      (Real.pi : ℂ) * nativeJNat 0 z := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have hh := integral_tsum_of_summable_integral_norm
    (integrable_jZeroPoissonTerm z) (summable_integral_norm_jZeroPoissonTerm z)
  have hsum (θ : ℝ) : (∑' n : ℕ, jZeroPoissonTerm z n θ) = Complex.cos (z * (Real.sin θ : ℂ)) :=
    (Complex.hasSum_cos _).tsum_eq
  simp_rw [hsum, integral_jZeroPoissonTerm] at hh
  rw [tsum_mul_left] at hh
  rw [nativeJNat_eq_series, pow_zero, one_mul]
  exact hh.symm

theorem nativeJNat_zero_real_integral (x : ℝ) :
    nativeJNat 0 x =
      (((Real.pi)⁻¹ * ∫ θ : ℝ in 0..Real.pi, Real.cos (x * Real.sin θ) : ℝ) : ℂ) := by
  have hh := integral_cos_sin_eq_nativeJNat_zero x
  have hreal : (∫ θ : ℝ in 0..Real.pi, Complex.cos ((x : ℂ) * (Real.sin θ : ℂ))) =
      ((∫ θ : ℝ in 0..Real.pi, Real.cos (x * Real.sin θ) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    exact intervalIntegral.integral_ofReal
  rw [hreal] at hh
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [hh]
  field_simp

/-- The genuine native zero-order kernel is bounded by one on the full real axis. -/
theorem norm_nativeJNat_zero_real_le_one (x : ℝ) : ‖nativeJNat 0 x‖ ≤ 1 := by
  have hb : ‖∫ θ : ℝ in 0..Real.pi,
      Complex.cos ((x : ℂ) * (Real.sin θ : ℂ))‖ ≤ Real.pi := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := Real.pi) (C := 1) (f := fun θ : ℝ =>
        Complex.cos ((x : ℂ) * (Real.sin θ : ℂ))) (fun θ _ => by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _)
    simpa only [sub_zero, abs_of_pos Real.pi_pos, one_mul] using hh
  rw [integral_cos_sin_eq_nativeJNat_zero, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le] at hb
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp (by simpa only [mul_one] using hb)

end

end Erdos287.KuznetsovRadial
