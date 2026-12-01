import Erdos287.BesselTransform.KGlobalFrequency

namespace Erdos287.BesselTransform

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma norm_oppositeSignKernel_global_argument {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤
      32 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt x := by
  have hc : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
    rw [show Real.pi * |t| = |Real.pi * t| by rw [abs_mul, abs_of_pos Real.pi_pos], Real.cosh_abs]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hc]
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * t) * ‖K (2 * Complex.I * (t : ℂ)) x‖) := by
      have hh := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * t) * ‖K (2 * Complex.I * (t : ℂ)) x‖ by positivity)
      nlinarith
    _ ≤ 2 * (16 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt x) :=
      mul_le_mul_of_nonneg_left (cosh_mul_norm_K_two_imag_global_argument hx t) (by norm_num)
    _ = _ := by ring

end
end Erdos287.BesselTransform
