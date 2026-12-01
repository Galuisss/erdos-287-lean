import Erdos287.KuznetsovRadial.SameSignHeatDerivative
import Erdos287.KuznetsovRadial.SameSignOrderInverse

/-! Actual absolute integrability of the differentiated same-sign order transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem integrable_mul_sameSignTransform_real {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (fun t : ℝ => (t : ℂ) * sameSignTransform g.physical (t : ℂ)) := by
  let C : ℝ := Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hD := derivativeBudget_nonneg g
    dsimp [C]
    positivity
  have hc : Continuous (fun t : ℝ => (t : ℂ) * sameSignTransform g.physical (t : ℂ)) :=
    Complex.continuous_ofReal.mul (continuous_sameSignTransform_real g hY)
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hr : 0 ≤ |t| := abs_nonneg t
    have hden : |t| * (1 + t ^ 2) ≤ (1 + |t|) ^ 4 := by
      calc
        _ ≤ (1 + |t|) * (1 + |t|) ^ 2 :=
          mul_le_mul (by linarith) (by nlinarith [sq_abs t]) (by positivity) (by positivity)
        _ = (1 + |t|) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + |t|) (by norm_num : 3 ≤ 4)
    apply (mul_le_mul_of_nonneg_left (sameSignTransform_real_upper g hY) hr).trans
    change |t| * (C / (1 + |t|) ^ 4) ≤ C * (1 + t ^ 2)⁻¹
    rw [← div_eq_mul_inv]
    calc
      _ = (|t| * C) / (1 + |t|) ^ 4 := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4) (by positivity)).mpr
        (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hden)]))

/-- The actual heat derivative and its actual Fourier transform are both absolutely integrable. -/
theorem integrable_cosineHeatDerivative_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (𝓕 (cosineHeatDerivative g)) := by
  have hi := ((integrable_mul_sameSignTransform_real g hY).comp_mul_left' Real.pi_ne_zero).const_mul
    (-2 * Complex.I)
  apply hi.congr
  exact Eventually.of_forall (fun w => by
    dsimp only
    rw [cosineHeatDerivative_fourier g hY]
    push_cast
    ring)

end

end Erdos287.KuznetsovRadial
