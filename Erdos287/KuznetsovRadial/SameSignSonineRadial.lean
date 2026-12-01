import Erdos287.KuznetsovRadial.SameSignSonineAddition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Actual radial Sonine transmutation shifts the native Hankel frequency by one. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma besselSeries_zero_add_radial (z w : ℂ) (x : ℝ) :
    besselSeries 0 ((z + w) * (x : ℂ) ^ 2) =
      besselSeries 0 (z * (x : ℂ) ^ 2) +
        2 * w * ∫ r : ℝ in 0..x, (r : ℂ) *
          (besselSeries 0 (z * (r : ℂ) ^ 2) *
            besselSeries 1 (w * ((x : ℂ) ^ 2 - (r : ℂ) ^ 2))) := by
  let F : ℝ → ℂ := fun u => besselSeries 0 (z * (u : ℂ)) *
    besselSeries 1 (w * ((x : ℂ) ^ 2 - (u : ℂ)))
  have hB (n : ℕ) : Continuous (besselSeries n) :=
    (show Differentiable ℂ (besselSeries n) from
      fun u => (hasDerivAt_besselSeries n u).differentiableAt).continuous
  have hc : Continuous F := by
    exact ((hB 0).comp (by fun_prop)).mul ((hB 1).comp (by fun_prop))
  have hsub := intervalIntegral.integral_deriv_smul_comp
    (f := fun r : ℝ => r ^ 2) (f' := fun r => 2 * r) (g := F)
    (a := 0) (b := x)
    (fun r _ => by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r)
    (by fun_prop) hc
  simp only [zero_pow (by decide : 2 ≠ 0), Function.comp_apply] at hsub
  have hscale := intervalIntegral.smul_integral_comp_mul_left (f := F) (a := 0) (b := 1) (x ^ 2)
  simp only [mul_zero, mul_one] at hscale
  have hrad : (∫ r : ℝ in 0..x, (2 * r : ℝ) • F (r ^ 2)) =
      (2 : ℂ) * ∫ r : ℝ in 0..x, (r : ℂ) *
        (besselSeries 0 (z * (r : ℂ) ^ 2) *
          besselSeries 1 (w * ((x : ℂ) ^ 2 - (r : ℂ) ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [F, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    ring
  have hadd := besselSeries_zero_add_sonine (z * (x : ℂ) ^ 2) (w * (x : ℂ) ^ 2)
  have he : (∫ t : ℝ in 0..1, besselSeries 0 (z * (x : ℂ) ^ 2 * (t : ℂ)) *
      besselSeries 1 (w * (x : ℂ) ^ 2 * (1 - (t : ℂ)))) =
        ∫ t : ℝ in 0..1, F (x ^ 2 * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [F, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 2 <;> ring
  rw [he] at hadd
  have hm := congrArg (fun v : ℂ => w * v) hscale
  rw [← hsub, hrad] at hm
  simp only [Complex.real_smul, Complex.ofReal_pow] at hm
  rw [show z * (x : ℂ) ^ 2 + w * (x : ℂ) ^ 2 = (z + w) * (x : ℂ) ^ 2 by ring] at hadd
  linear_combination hadd + hm

/-- The exact native J₀ frequency shift underlying the same-sign Watson limit. -/
theorem nativeJNat_zero_sqrt_add_one (q x : ℝ) :
    nativeJNat 0 (((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) =
      nativeJNat 0 (((q * x : ℝ) : ℂ)) -
        (1 / 2 : ℂ) * ∫ r : ℝ in 0..x, (r : ℂ) *
          (nativeJNat 0 (((q * r : ℝ) : ℂ)) *
            besselSeries 1 (((-(x ^ 2 - r ^ 2) / 4 : ℝ) : ℂ))) := by
  have hh := besselSeries_zero_add_radial (-((q : ℂ) ^ 2) / 4) (-1 / 4) x
  have hs : ((Real.sqrt (q ^ 2 + 1) : ℝ) : ℂ) ^ 2 = (q : ℂ) ^ 2 + 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  simp only [nativeJNat_eq_series, pow_zero, one_mul]
  have hleft : -((((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) / 2) ^ 2 =
      (-((q : ℂ) ^ 2) / 4 + -1 / 4) * (x : ℂ) ^ 2 := by
    rw [Complex.ofReal_mul]
    calc
      _ = -((Real.sqrt (q ^ 2 + 1) : ℂ) ^ 2 * (x : ℂ) ^ 2) / 4 := by ring
      _ = _ := by rw [hs]; ring
  have harg (r : ℝ) : -((((q * r : ℝ) : ℂ)) / 2) ^ 2 =
      (-((q : ℂ) ^ 2) / 4) * (r : ℂ) ^ 2 := by push_cast; ring
  have htail (r : ℝ) : (((-(x ^ 2 - r ^ 2) / 4 : ℝ) : ℂ)) =
      (-1 / 4 : ℂ) * ((x : ℂ) ^ 2 - (r : ℂ) ^ 2) := by push_cast; ring
  rw [hleft, harg]
  simp_rw [harg, htail]
  linear_combination hh

end

end Erdos287.KuznetsovRadial
