import Erdos287.BesselTransform.KGlobalArgument

/-! The true shifted K kernel has a global argument bound with polynomial spectral loss. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

lemma cosh_mul_norm_K_imag_global_large {x y : ℝ} (hx : 0 < x) (hy : 2 ≤ y) :
    Real.cosh (Real.pi * y / 2) * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      8 * Real.exp 1 * Real.sqrt (1 + y) / Real.sqrt x := by
  have hy0 : 0 < y := by linarith
  have hδ := kShiftAngle_bounds hy
  have hc : 0 < Real.cos (kShiftAngle y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ.2⟩
  have ha : 0 < x * Real.cos (kShiftAngle y) := mul_pos hx hc
  have hb : 0 < x / (2 * y) := by positivity
  have harg : x / (2 * y) ≤ x * Real.cos (kShiftAngle y) := by
    have hh := mul_le_mul_of_nonneg_left (kShiftAngle_cos_lower hy) hx.le
    simpa only [mul_one_div] using hh
  have hK0 : SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) ≤
      4 * Real.sqrt (2 * y) / Real.sqrt x := by
    calc
      _ ≤ 4 / Real.sqrt (x * Real.cos (kShiftAngle y)) := realK_zero_gaussian_upper ha
      _ ≤ 4 / Real.sqrt (x / (2 * y)) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hb) (Real.sqrt_le_sqrt harg)
      _ = _ := by
        rw [Real.sqrt_div hx.le]
        field_simp
  have hs : Real.sqrt (2 * y) ≤ 2 * Real.sqrt (1 + y) := by
    have hh := Real.sqrt_le_sqrt (show 2 * y ≤ 4 * (1 + y) by linarith)
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), (show Real.sqrt (4 : ℝ) = 2 by norm_num)] using hh
  have hK := norm_K_imag_le_shift hx hy0.le hδ.1 hδ.2
  calc
    _ ≤ (Real.cosh (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y)) *
        SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) := by
      have hh := mul_le_mul_of_nonneg_left hK (Real.cosh_pos (Real.pi * y / 2)).le
      nlinarith
    _ ≤ Real.exp 1 * (4 * Real.sqrt (2 * y) / Real.sqrt x) :=
      mul_le_mul (kShiftAngle_prefactor hy) hK0 (realK_nonneg _ _) (Real.exp_pos _).le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * Real.exp 1 / Real.sqrt x by positivity)
      convert hh using 1 <;> ring

/-- No small-argument restriction remains in the actual contour-shift estimate. -/
theorem cosh_mul_norm_K_imag_global_argument {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.cosh (Real.pi * y / 2) * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      8 * Real.exp Real.pi * Real.sqrt (1 + y) / Real.sqrt x := by
  by_cases hy2 : 2 ≤ y
  · apply (cosh_mul_norm_K_imag_global_large hx hy2).trans
    gcongr
    linarith [Real.pi_gt_three]
  · have hy2' : y < 2 := lt_of_not_ge hy2
    have hc : Real.cosh (Real.pi * y / 2) ≤ Real.exp Real.pi := by
      apply (SpectralKernel.cosh_le_exp_of_nonneg (by positivity)).trans
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hs : (1 : ℝ) ≤ Real.sqrt (1 + y) := Real.one_le_sqrt.mpr (by linarith)
    calc
      _ ≤ Real.exp Real.pi * (4 / Real.sqrt x) :=
        mul_le_mul hc (norm_K_imag_global_argument hx) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * Real.exp Real.pi / Real.sqrt x by positivity)
        calc
          Real.exp Real.pi * (4 / Real.sqrt x) = 4 * Real.exp Real.pi / Real.sqrt x := by ring
          _ ≤ 8 * Real.exp Real.pi / Real.sqrt x := by gcongr <;> norm_num
          _ ≤ _ := by convert hh using 1 <;> ring

/-- Full real spectral line, at every positive physical argument. -/
theorem cosh_mul_norm_K_two_imag_global_argument {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.cosh (Real.pi * t) * ‖K (2 * Complex.I * (t : ℂ)) x‖ ≤
      16 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt x := by
  have hh := cosh_mul_norm_K_imag_global_argument hx (y := 2 * |t|) (by positivity)
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hKa : K (2 * Complex.I * (t : ℂ)) x = K (((2 * |t| : ℝ) : ℂ) * Complex.I) x := by
    rw [he, ← K_imag_abs_order]
    congr 3
    simp [abs_mul]
  have hc : Real.cosh (Real.pi * (2 * |t|) / 2) = Real.cosh (Real.pi * t) := by
    rw [show Real.pi * (2 * |t|) / 2 = |Real.pi * t| by rw [abs_mul, abs_of_pos Real.pi_pos]; ring,
      Real.cosh_abs]
  rw [hc, ← hKa] at hh
  have hs : Real.sqrt (1 + 2 * |t|) ≤ 2 * Real.sqrt (1 + |t|) := by
    have hs' := Real.sqrt_le_sqrt (show 1 + 2 * |t| ≤ 4 * (1 + |t|) by linarith [abs_nonneg t])
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), (show Real.sqrt (4 : ℝ) = 2 by norm_num)] using hs'
  apply hh.trans
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * Real.exp Real.pi / Real.sqrt x by positivity)
  convert hm using 1 <;> ring

end
end Erdos287.BesselTransform
