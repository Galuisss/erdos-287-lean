import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroLabelBudget
import Erdos287.RootDistributionReduction.PrefixZeroMode.LargeRatioNumerics

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem zero_label_small_decay {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    45 * Real.exp (v ^ (1 / 1000 : ℝ) - Real.sqrt v / 2) ≤ Real.exp (-Real.sqrt v / 4) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hs0 := Real.sqrt_nonneg v
  have hslarge : 10000 ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt (show (10000 : ℝ) ^ (2 : ℕ) ≤ v by nlinarith only [hv])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)] using hh
  have hu : 8 ≤ Real.sqrt (Real.sqrt v) := by
    have hh := Real.sqrt_le_sqrt (show (8 : ℝ) ^ (2 : ℕ) ≤ Real.sqrt v by linarith only [hslarge])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] using hh
  have hpower : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt (Real.sqrt v) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hv0]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hquarter : Real.sqrt (Real.sqrt v) ≤ Real.sqrt v / 8 := by
    nlinarith only [Real.sq_sqrt hs0,
      mul_nonneg (Real.sqrt_nonneg (Real.sqrt v)) (sub_nonneg.mpr hu)]
  have h45 : (45 : ℝ) ≤ Real.exp 45 := by linarith only [Real.add_one_le_exp (45 : ℝ)]
  calc
    _ ≤ Real.exp 45 * Real.exp (v ^ (1 / 1000 : ℝ) - Real.sqrt v / 2) :=
      mul_le_mul_of_nonneg_right h45 (Real.exp_pos _).le
    _ = Real.exp (45 + v ^ (1 / 1000 : ℝ) - Real.sqrt v / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hpower, hquarter, hslarge])

theorem zero_label_large_factor {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    5 * Real.exp (v ^ (1 / 1000 : ℝ)) * Real.exp (4 / (10 : ℝ) ^ 18 * v) ≤ Real.exp (v / 1000) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hslarge : 10000 ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt (show (10000 : ℝ) ^ (2 : ℕ) ≤ v by nlinarith only [hv])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)] using hh
  have hslinear : 10000 * Real.sqrt v ≤ v := by
    nlinarith only [Real.sq_sqrt hv0, mul_nonneg (sub_nonneg.mpr hslarge) (Real.sqrt_nonneg v)]
  have hpower : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have h5 : (5 : ℝ) ≤ Real.exp 5 := by linarith only [Real.add_one_le_exp (5 : ℝ)]
  calc
    _ ≤ Real.exp 5 * Real.exp (v ^ (1 / 1000 : ℝ)) * Real.exp (4 / (10 : ℝ) ^ 18 * v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (5 + v ^ (1 / 1000 : ℝ) + 4 / (10 : ℝ) ^ 18 * v) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hv, hslinear, hpower])

/-- The actual large-gcd cutoff pays both the complete divisor-label loss and
the pointwise cost of the two original HB columns. -/
theorem zero_label_large_decay_M26 {N V X : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hV : Real.exp (Real.log N / 15) ≤ V) (hX : 0 ≤ X) (hXV : X ≤ 2 * V) :
    5 * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * N ^ (4 / (10 : ℝ) ^ 18) *
      (2 * X ^ (2 : ℕ) / (⌊V * Real.exp (-(3 * Real.sqrt (Real.log N)))⌋₊ : ℝ) + X) ≤
        V ^ (2 : ℕ) * N ^ (-(1 / 100 : ℝ)) := by
  have hv : (10 : ℝ) ^ 24 ≤ Real.log N := by
    apply (show (10 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (128 : ℕ) by norm_num).trans
    apply two_pow_le_log_of_M26_quarter_le _ hN
    have hh := threshold_exponent_ge_1024
    omega
  have hN0 := pos_of_M26_quarter_le hN
  have hh := (large_ratio_floor_budget hv hV hX hXV).2
  have hfactor := zero_label_large_factor hv
  rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0]
  rw [show Real.log N * (4 / (10 : ℝ) ^ 18) = 4 / (10 : ℝ) ^ 18 * Real.log N by ring,
    show Real.log N * -(1 / 100 : ℝ) = -Real.log N / 100 by ring]
  have hpart : 0 ≤ 2 * X ^ (2 : ℕ) /
      (⌊V * Real.exp (-(3 * Real.sqrt (Real.log N)))⌋₊ : ℝ) + X := by positivity
  have hmul := mul_le_mul_of_nonneg_right hfactor hpart
  apply hmul.trans
  simpa only [mul_comm] using hh

end

end Erdos287.PairPrimeMoment
