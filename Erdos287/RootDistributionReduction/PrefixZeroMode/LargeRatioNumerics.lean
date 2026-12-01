import Erdos287.CommonScale

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem large_ratio_floor_budget {v V X : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v)
    (hV : Real.exp (v / 15) ≤ V) (hX : 0 ≤ X) (hXV : X ≤ 2 * V) :
    0 < ⌊V * Real.exp (-(3 * Real.sqrt v))⌋₊ ∧
      (2 * X ^ (2 : ℕ) / (⌊V * Real.exp (-(3 * Real.sqrt v))⌋₊ : ℝ) + X) *
        Real.exp (v / 1000) ≤ V ^ (2 : ℕ) * Real.exp (-v / 100) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hs := Real.sq_sqrt hv0
  have hs0 := Real.sqrt_nonneg v
  have hslarge : 10000 ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt (show (10000 : ℝ) ^ (2 : ℕ) ≤ v by nlinarith only [hv])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)] using hh
  have hslinear : 10000 * Real.sqrt v ≤ v := by
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hslarge) hs0]
  have hV0 : 0 < V := (Real.exp_pos _).trans_le hV
  let T : ℝ := V * Real.exp (-(3 * Real.sqrt v))
  have hT : 2 ≤ T := by
    calc
      2 ≤ Real.exp 1 := by have hh := Real.add_one_le_exp (1 : ℝ); norm_num only at hh; exact hh
      _ ≤ Real.exp (v / 15 - 3 * Real.sqrt v) :=
        Real.exp_le_exp.mpr (by nlinarith only [hv, hslinear])
      _ = Real.exp (v / 15) * Real.exp (-(3 * Real.sqrt v)) := by rw [← Real.exp_add]; congr 1
      _ ≤ T := mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le
  have hfloor : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
    have hh := Nat.sub_one_lt_floor T
    linarith only [hh, hT]
  have hfloor0 : (0 : ℝ) < ⌊T⌋₊ := by linarith only [hfloor, hT]
  constructor
  · exact_mod_cast hfloor0
  · have ht0 : 0 < T := by linarith only [hT]
    have hXsq : X ^ (2 : ℕ) ≤ 4 * V ^ (2 : ℕ) := by nlinarith only [hX, hXV]
    have hmain : 2 * X ^ (2 : ℕ) / (⌊T⌋₊ : ℝ) + X ≤ 20 * V * Real.exp (3 * Real.sqrt v) := by
      calc
        _ ≤ 2 * (4 * V ^ (2 : ℕ)) / (T / 2) + 2 * V := by
          exact add_le_add (div_le_div₀ (by positivity) (by linarith only [hXsq]) (by positivity) hfloor) hXV
        _ = 16 * V * Real.exp (3 * Real.sqrt v) + 2 * V := by
          dsimp only [T]
          rw [Real.exp_neg]
          field_simp [hV0.ne', Real.exp_ne_zero]
          <;> ring
        _ ≤ _ := by
          have he : 1 ≤ Real.exp (3 * Real.sqrt v) := Real.one_le_exp (by positivity)
          nlinarith only [he, hV0, mul_nonneg hV0.le (sub_nonneg.mpr he)]
    have hexp : 20 + 3 * Real.sqrt v + v / 1000 ≤ v / 15 - v / 100 := by
      nlinarith only [hv, hslinear]
    calc
      _ ≤ (20 * V * Real.exp (3 * Real.sqrt v)) * Real.exp (v / 1000) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
      _ ≤ (Real.exp 20 * V * Real.exp (3 * Real.sqrt v)) * Real.exp (v / 1000) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show (20 : ℝ) ≤ Real.exp 20 by linarith only [Real.add_one_le_exp (20 : ℝ)]) hV0.le)
            (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = V * Real.exp (20 + 3 * Real.sqrt v + v / 1000) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ V * Real.exp (v / 15 - v / 100) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hV0.le
      _ = V * Real.exp (v / 15) * Real.exp (-v / 100) := by
        have he : Real.exp (v / 15 - v / 100) = Real.exp (v / 15) * Real.exp (-v / 100) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he]
        ring
      _ ≤ V ^ (2 : ℕ) * Real.exp (-v / 100) := by
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hV0.le) (Real.exp_pos (-v / 100)).le]

end

end Erdos287.PairPrimeMoment
