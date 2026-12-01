import Erdos287.KuznetsovRadial.SameSignArgumentDerivative
import Erdos287.KuznetsovRadial.SameSignNeumannIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual odd-J projection as the radius-one zero-order Hankel projection. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

@[fun_prop] lemma continuous_nativeJNat (n : ℕ) : Continuous (nativeJNat n) := by
  apply Differentiable.continuous (𝕜 := ℂ)
  intro z
  convert! (Complex.analyticAt_besselJ_int (n : ℤ) z).differentiableAt using 1

def hankelLommelPrimitive (x y z : ℂ) : ℂ :=
  (x * z) * nativeJNat 1 (x * z) * nativeJNat 0 (y * z) -
    (y * z) * nativeJNat 1 (y * z) * nativeJNat 0 (x * z)

lemma hasDerivAt_hankelLommelPrimitive (x y z : ℂ) :
    HasDerivAt (hankelLommelPrimitive x y)
      (z * (x ^ 2 - y ^ 2) * nativeJNat 0 (x * z) * nativeJNat 0 (y * z)) z := by
  have hx := (hasDerivAt_mul_nativeJNat_one (x * z)).comp z ((hasDerivAt_id z).const_mul x)
  have hy := (hasDerivAt_mul_nativeJNat_one (y * z)).comp z ((hasDerivAt_id z).const_mul y)
  have hx0 := (hasDerivAt_nativeJNat_zero (x * z)).comp z ((hasDerivAt_id z).const_mul x)
  have hy0 := (hasDerivAt_nativeJNat_zero (y * z)).comp z ((hasDerivAt_id z).const_mul y)
  have hh := (hx.mul hy0).sub (hy.mul hx0)
  simp only [Function.comp_def, Pi.mul_apply, id_eq] at hh
  change HasDerivAt (hankelLommelPrimitive x y) _ z at hh
  apply hh.congr_deriv
  ring

def hankelZeroLowKernel (x y : ℂ) : ℂ :=
  ∫ r : ℝ in 0..1, (r : ℂ) * nativeJNat 0 (x * r) * nativeJNat 0 (y * r)

/-- The radius-one Hankel kernel has the exact native J₀/J₁ boundary value. -/
theorem hankelZeroLowKernel_lommel (x y : ℂ) :
    (x ^ 2 - y ^ 2) * hankelZeroLowKernel x y =
      x * nativeJNat 1 x * nativeJNat 0 y - y * nativeJNat 0 x * nativeJNat 1 y := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => hankelLommelPrimitive x y s)
      ((r : ℂ) * (x ^ 2 - y ^ 2) * nativeJNat 0 (x * r) * nativeJNat 0 (y * r)) r :=
    (hasDerivAt_hankelLommelPrimitive x y r).comp_ofReal
  have hc : Continuous (fun r : ℝ =>
      (r : ℂ) * (x ^ 2 - y ^ 2) * nativeJNat 0 (x * r) * nativeJNat 0 (y * r)) := by fun_prop
  calc
    _ = ∫ r : ℝ in 0..1,
        (r : ℂ) * (x ^ 2 - y ^ 2) * nativeJNat 0 (x * r) * nativeJNat 0 (y * r) := by
      rw [hankelZeroLowKernel, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = hankelLommelPrimitive x y 1 - hankelLommelPrimitive x y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)
    _ = _ := by simp only [hankelLommelPrimitive, mul_one, mul_zero, zero_mul, sub_self, sub_zero]; ring

/-- The concrete odd-order Neumann kernel is the low radial Fourier projection kernel. -/
theorem neumannKernel_eq_hankelZeroLowKernel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 2 ≠ y ^ 2) :
    neumannKernel x y = x * y * hankelZeroLowKernel x y := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  rw [neumannKernel_lommel hx hy]
  calc
    _ = x * y * ((x ^ 2 - y ^ 2) * hankelZeroLowKernel x y) := by rw [hankelZeroLowKernel_lommel]
    _ = _ := by ring

/-- The actual discrete source projection is an explicit radius-one Hankel source integral. -/
theorem neumannProjection_eq_hankelZeroLowIntegral {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = ∫ u : ℝ,
      ((x : ℂ) * (Real.exp u : ℂ) * hankelZeroLowKernel x (Real.exp u)) * g.profile u := by
  rw [neumannProjection_eq_kernelIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (Real.log x)] with u hu
  have hxy : (x : ℂ) ^ 2 ≠ (Real.exp u : ℂ) ^ 2 := by
    intro h
    have hR : x ^ 2 = (Real.exp u) ^ 2 := by exact_mod_cast h
    have he : Real.exp u = x := by nlinarith [Real.exp_pos u]
    have hh := congrArg Real.log he
    exact hu (by simpa only [Real.log_exp] using hh)
  rw [neumannKernel_eq_hankelZeroLowKernel (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') hxy]

end

end Erdos287.KuznetsovRadial
