import Erdos287.LogTanhFourier.Expansion
import Mathlib.Analysis.Fourier.FourierTransform

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform Real
open scoped Topology ENNReal FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma fourier_exp_neg_abs {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun x : ℝ => (Real.exp (-a * |x|) : ℂ)) w =
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
  let z : ℂ := ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  have hz : z.re = 0 := by simp [z]
  have hp : (-(a : ℂ) + z).re < 0 := by simp [hz]; linarith
  have hm : 0 < ((a : ℂ) + z).re := by simpa [hz] using ha
  let F : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) *
    (Real.exp (-a * |x|) : ℂ)
  have heq {x : ℝ} : F x = Complex.exp (z * x + ↑(-a * |x|)) := by
    dsimp [F, z]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), F x = Complex.exp ((-(a : ℂ) + z) * x) := by
    intro x hx
    rw [heq, abs_of_pos (show 0 < x from hx)]
    congr 1
    push_cast
    ring
  have hneg : ∀ x ∈ Iic (0 : ℝ), F x = Complex.exp (((a : ℂ) + z) * x) := by
    intro x hx
    rw [heq, abs_of_nonpos (show x ≤ 0 from hx)]
    congr 1
    push_cast
    ring
  have hip : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hp 0).congr_fun (fun x hx => (hpos x hx).symm) measurableSet_Ioi
  have him : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hm 0).congr_fun (fun x hx => (hneg x hx).symm) measurableSet_Iic
  rw [fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, F x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi him hip]
  rw [setIntegral_congr_fun measurableSet_Iic hneg,
    setIntegral_congr_fun measurableSet_Ioi hpos,
    integral_exp_mul_complex_Iic hm, integral_exp_mul_complex_Ioi hp]
  have hmz : (a : ℂ) + z ≠ 0 := by
    intro h
    have hr : a = 0 := by simpa [hz] using congrArg Complex.re h
    exact ha.ne' hr
  have hpz : -(a : ℂ) + z ≠ 0 := by
    intro h
    have hr : a = 0 := by simpa [hz] using congrArg Complex.re h
    exact ha.ne' hr
  have hprod : ((a : ℂ) + z) * (-(a : ℂ) + z) =
      -((a ^ 2 + (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, ← sub_eq_add_neg]
  change 1 / ((a : ℂ) + z) - 1 / (-(a : ℂ) + z) = _
  rw [div_sub_div _ _ hmz hpz, one_mul, mul_one, hprod]
  rw [show -(a : ℂ) + z - ((a : ℂ) + z) = -(2 * (a : ℂ)) by ring,
    neg_div_neg_eq]
  push_cast
  ring

end
end Erdos287.KuznetsovRadial
