import Erdos287.RootDistributionReduction.PrefixZeroMode.LargeRatioNumerics

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIIShared_large_ratio_floor_bound {v V X : ℝ}
    (hV : 0 < V) (hX : 0 ≤ X) (hXV : X ≤ 2 * V)
    (hH : 0 < ⌊V * Real.exp (-(3 * Real.sqrt v))⌋₊) :
    2 * X ^ (2 : ℕ) / (⌊V * Real.exp (-(3 * Real.sqrt v))⌋₊ : ℝ) + X ≤
      20 * V * Real.exp (3 * Real.sqrt v) := by
  let T : ℝ := V * Real.exp (-(3 * Real.sqrt v))
  have hfloor1 : (1 : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hH
  have hfloor : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
    have hh := Nat.sub_one_lt_floor T
    linarith only [hh, hfloor1]
  have hT : 0 < T := mul_pos hV (Real.exp_pos _)
  have hXsq : X ^ (2 : ℕ) ≤ 4 * V ^ (2 : ℕ) := by nlinarith only [hX, hXV]
  calc
    _ ≤ 2 * (4 * V ^ (2 : ℕ)) / (T / 2) + 2 * V :=
      add_le_add (div_le_div₀ (by positivity) (by linarith only [hXsq]) (by positivity) hfloor) hXV
    _ = 16 * V * Real.exp (3 * Real.sqrt v) + 2 * V := by
      dsimp only [T]
      rw [Real.exp_neg]
      field_simp [hV.ne', Real.exp_ne_zero]
      <;> ring
    _ ≤ _ := by
      have he : 1 ≤ Real.exp (3 * Real.sqrt v) := Real.one_le_exp (by positivity)
      nlinarith only [he, hV, mul_nonneg hV.le (sub_nonneg.mpr he)]

theorem typeIIShared_large_zero_decay {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    100 + v ^ (1 / 1000 : ℝ) + 3 * Real.sqrt v +
      (4 / (10 : ℝ) ^ 18 - 1 / 20000000000) * v ≤
      -(1 / 40000000000 : ℝ) * v := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hs0 := Real.sqrt_nonneg v
  have hs := Real.sq_sqrt hv0
  have hslarge : (10 : ℝ) ^ 12 ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt hv
    norm_num [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10)] at hh ⊢
    exact hh
  have hlinear : (10 : ℝ) ^ 12 * Real.sqrt v ≤ v := by
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hslarge) hs0]
  have hp : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  nlinarith only [hslarge, hlinear, hp]

theorem typeIIShared_large_zero_floor_budget {v V X S : ℝ}
    (hv : (10 : ℝ) ^ 24 ≤ v) (hV : Real.exp (v / 15) ≤ V)
    (hX : 0 ≤ X) (hXV : X ≤ 2 * V) (hS : 0 ≤ S)
    (hSV : S ≤ V * Real.exp (-(1 / 20000000000 : ℝ) * v)) :
    5 * Real.exp (v ^ (1 / 1000 : ℝ)) * Real.exp (4 / (10 : ℝ) ^ 18 * v) *
      (2 * X ^ (2 : ℕ) / (⌊V * Real.exp (-(3 * Real.sqrt v))⌋₊ : ℝ) + X) * S ≤
      V ^ (2 : ℕ) * Real.exp (-(1 / 40000000000 : ℝ) * v) := by
  have hV0 := (Real.exp_pos _).trans_le hV
  have hH := (large_ratio_floor_budget hv hV hX hXV).1
  have hmain := typeIIShared_large_ratio_floor_bound hV0 hX hXV hH
  calc
    _ ≤ 5 * Real.exp (v ^ (1 / 1000 : ℝ)) * Real.exp (4 / (10 : ℝ) ^ 18 * v) *
        (20 * V * Real.exp (3 * Real.sqrt v)) *
          (V * Real.exp (-(1 / 20000000000 : ℝ) * v)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmain (by positivity)) hSV hS (by positivity)
    _ = V ^ (2 : ℕ) * (100 * Real.exp (v ^ (1 / 1000 : ℝ) +
        3 * Real.sqrt v + (4 / (10 : ℝ) ^ 18 - 1 / 20000000000) * v)) := by
      have he : Real.exp (v ^ (1 / 1000 : ℝ) + 3 * Real.sqrt v +
          (4 / (10 : ℝ) ^ 18 - 1 / 20000000000) * v) =
          Real.exp (v ^ (1 / 1000 : ℝ)) * Real.exp (4 / (10 : ℝ) ^ 18 * v) *
            Real.exp (3 * Real.sqrt v) * Real.exp (-(1 / 20000000000 : ℝ) * v) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ V ^ (2 : ℕ) * (Real.exp 100 * Real.exp (v ^ (1 / 1000 : ℝ) +
        3 * Real.sqrt v + (4 / (10 : ℝ) ^ 18 - 1 / 20000000000) * v)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (show (100 : ℝ) ≤ Real.exp 100 by linarith only [Real.add_one_le_exp (100 : ℝ)])
          (Real.exp_nonneg _)) (sq_nonneg V)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [typeIIShared_large_zero_decay hv])) (sq_nonneg V)

end
end Erdos287.PairPrimeMoment
