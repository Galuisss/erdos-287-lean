import Erdos287.SpectralKernel.SquareTail
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The actual square-root-height Bessel solution of the horocycle eigenfunction equation. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set

def whittaker (r a y : ℝ) : ℝ := y ^ (1 / 2 : ℝ) * K r (a * y)

def whittakerDerivative (r a y : ℝ) : ℝ :=
  y ^ (1 / 2 : ℝ) * (K r (a * y) / (2 * y) + a * firstDerivative r (a * y))

def whittakerSecond (r a y : ℝ) : ℝ :=
  y ^ (1 / 2 : ℝ) * (-K r (a * y) / (4 * y ^ 2) +
    a * firstDerivative r (a * y) / y + a ^ 2 * secondDerivative r (a * y))

lemma whittaker_eq_sqrt (r a y : ℝ) : whittaker r a y = Real.sqrt y * K r (a * y) := by
  rw [whittaker, Real.sqrt_eq_rpow]

lemma hasDerivAt_halfPower {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) (y ^ (1 / 2 : ℝ) / (2 * y)) y := by
  have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hy.ne')
  rw [Real.rpow_sub_one hy.ne'] at h
  convert h using 1 <;> ring

theorem hasDerivAt_whittaker {r a y : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittaker r a) (whittakerDerivative r a y) y := by
  have hK := (hasDerivAt_K hr (mul_pos ha hy)).comp y ((hasDerivAt_id y).const_mul a)
  have h := (hasDerivAt_halfPower hy).mul hK
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) * K r (a * y)) _ y
  convert! h using 1
  dsimp [whittakerDerivative]
  ring

theorem hasDerivAt_whittakerDerivative {r a y : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittakerDerivative r a) (whittakerSecond r a y) y := by
  have hK := (hasDerivAt_K hr (mul_pos ha hy)).comp y ((hasDerivAt_id y).const_mul a)
  have hD := (hasDerivAt_firstDerivative hr (mul_pos ha hy)).comp y ((hasDerivAt_id y).const_mul a)
  have hQ := hK.div ((hasDerivAt_id y).const_mul 2) (by positivity : 2 * y ≠ 0)
  have hsum := hQ.add (hD.const_mul a)
  have h := (hasDerivAt_halfPower hy).mul hsum
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) *
    (K r (a * y) / (2 * y) + a * firstDerivative r (a * y))) _ y
  convert! h using 1
  dsimp [whittakerSecond]
  field_simp
  ring

theorem whittaker_eigen_equation {r a y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) :
    y ^ 2 * whittakerSecond r a y +
      (1 / 4 - r ^ 2 - a ^ 2 * y ^ 2) * whittaker r a y = 0 := by
  have heq : y ^ 2 * whittakerSecond r a y +
      (1 / 4 - r ^ 2 - a ^ 2 * y ^ 2) * whittaker r a y =
      y ^ (1 / 2 : ℝ) * ((a * y) ^ 2 * secondDerivative r (a * y) +
        (a * y) * firstDerivative r (a * y) - ((a * y) ^ 2 + r ^ 2) * K r (a * y)) := by
    dsimp [whittakerSecond, whittaker]
    field_simp
    ring
  rw [heq, K_bessel_equation hr hr' (mul_pos ha hy), mul_zero]

theorem whittaker_pos (r : ℝ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : 0 < whittaker r a y :=
  mul_pos (Real.rpow_pos_of_pos hy _) (K_pos r (mul_pos ha hy))

end

end Erdos287.SpectralKernel
