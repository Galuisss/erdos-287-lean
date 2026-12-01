import Erdos287.KuznetsovRadial.SameSignOrderAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual odd-order J coefficients at the holomorphic poles of the normalized DI kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1600000

def holomorphicPole (k : ℕ) : ℂ := ((2 * k + 1 : ℕ) : ℂ) * Complex.I / 2

def normalizedSameSignKernel (t : ℂ) (x : ℝ) : ℂ :=
  (Real.pi : ℂ) / (Complex.I * Complex.sinh (2 * (Real.pi : ℂ) * t)) *
    (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x)

lemma normalizedSameSignKernel_eq {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0)
    (hc : Complex.cosh ((Real.pi : ℂ) * t) ≠ 0) (x : ℝ) :
    normalizedSameSignKernel t x = sameSignKernel t x / Complex.cosh ((Real.pi : ℂ) * t) := by
  rw [normalizedSameSignKernel, sameSignKernel, ite_eq_right ht,
    show 2 * (Real.pi : ℂ) * t = 2 * ((Real.pi : ℂ) * t) by ring, Complex.sinh_two_mul]
  field_simp
  <;> ring

lemma holomorphicPole_argument (k : ℕ) :
    2 * (Real.pi : ℂ) * holomorphicPole k = ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
  unfold holomorphicPole
  ring

lemma sinh_holomorphicPole (k : ℕ) : Complex.sinh (2 * (Real.pi : ℂ) * holomorphicPole k) = 0 := by
  rw [holomorphicPole_argument, Complex.sinh_mul_I, Complex.sin_nat_mul_pi, zero_mul]

lemma cosh_holomorphicPole (k : ℕ) : Complex.cosh (2 * (Real.pi : ℂ) * holomorphicPole k) = -1 := by
  rw [holomorphicPole_argument, Complex.cosh_mul_I]
  rw [show (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) = (((2 * k + 1 : ℕ) : ℝ) * Real.pi : ℝ) by push_cast; rfl,
    ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, Complex.ofReal_neg, Complex.ofReal_one]

lemma nativeJ_difference_holomorphicPole (k : ℕ) (x : ℝ) :
    Complex.besselJ (2 * Complex.I * holomorphicPole k) x -
      Complex.besselJ (-2 * Complex.I * holomorphicPole k) x =
        -2 * Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) x := by
  have hp : 2 * Complex.I * holomorphicPole k = -((2 * k + 1 : ℕ) : ℂ) := by
    unfold holomorphicPole
    ring_nf
    simp [Complex.I_sq]
  have hm : -2 * Complex.I * holomorphicPole k = ((2 * k + 1 : ℕ) : ℂ) := by
    unfold holomorphicPole
    ring_nf
    simp [Complex.I_sq]
  rw [hp, hm]
  have hneg := Complex.besselJ_neg_int (2 * k + 1 : ℕ) (x : ℂ)
  simp only [Int.cast_natCast, zpow_natCast, pow_add, pow_mul, neg_one_sq, one_pow,
    pow_one, one_mul] at hneg
  rw [hneg]
  ring

lemma hasDerivAt_sinh_holomorphicPole (k : ℕ) :
    HasDerivAt (fun t : ℂ => Complex.sinh (2 * (Real.pi : ℂ) * t))
      (-2 * (Real.pi : ℂ)) (holomorphicPole k) := by
  have hh := (Complex.hasDerivAt_sinh (2 * (Real.pi : ℂ) * holomorphicPole k)).comp (holomorphicPole k)
    ((hasDerivAt_id (holomorphicPole k)).const_mul (2 * (Real.pi : ℂ)))
  simpa only [Function.comp_def, cosh_holomorphicPole, mul_one, neg_one_mul, neg_mul, one_mul] using hh

lemma tendsto_holomorphicPole_reciprocal (k : ℕ) :
    Tendsto (fun t : ℂ => (t - holomorphicPole k) / Complex.sinh (2 * (Real.pi : ℂ) * t))
      (𝓝[≠] (holomorphicPole k)) (𝓝 ((-2 * (Real.pi : ℂ))⁻¹)) := by
  have hh := (hasDerivAt_sinh_holomorphicPole k).tendsto_slope
  simp only [slope_fun_def_field, sinh_holomorphicPole, sub_zero] at hh
  have hn : -2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simpa only [inv_div] using hh.inv₀ hn

/-- The exact genuine simple-pole coefficient is the native odd integral J kernel. -/
theorem normalizedSameSignKernel_holomorphicPole_limit {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (k : ℕ) :
    Tendsto (fun t : ℂ => (t - holomorphicPole k) * normalizedSameSignKernel t x)
      (𝓝[≠] (holomorphicPole k))
      (𝓝 (-Complex.I * Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) x)) := by
  have hJ := (differentiable_nativeJ_order hx hx').continuous
  have hp : Continuous (fun t : ℂ => Complex.besselJ (2 * Complex.I * t) x) :=
    hJ.comp (by fun_prop)
  have hm : Continuous (fun t : ℂ => Complex.besselJ (-2 * Complex.I * t) x) :=
    hJ.comp (by fun_prop)
  have hlim := ((tendsto_holomorphicPole_reciprocal k).mul_const ((Real.pi : ℂ) / Complex.I)).mul
    ((hp.sub hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [Pi.sub_apply] at hlim
  rw [nativeJ_difference_holomorphicPole] at hlim
  have hconst : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) * (-2) = -Complex.I := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> simp [Complex.I_sq]
  have hv : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) *
      (-2 * Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) x) =
        -Complex.I * Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) x := by
    rw [← mul_assoc, hconst]
  rw [hv] at hlim
  convert hlim using 1
  funext t
  unfold normalizedSameSignKernel
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end

end Erdos287.KuznetsovRadial
