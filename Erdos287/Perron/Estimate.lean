import Erdos287.Perron.ContourShift
import Erdos287.PerronBudget

/-! The shifted Möbius Perron integral at the source's explicit threshold. -/

noncomputable section

set_option exponentiation.threshold 2048

open Complex Real MeasureTheory Set

namespace Erdos287.Perron

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual smoothed inverse-L contour integral is at most `T^(99/100)`. -/
theorem norm_moebius_contour_le (hχ : χ ≠ 1) {T : ℝ}
    (hT : Real.exp 1000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 1000000 : ℝ)) :
    ‖verticalIntegral (moebiusIntegrand χ T (T ^ (-(1 / 100000 : ℝ)))) 2‖ ≤
      T ^ (99 / 100 : ℝ) := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1000000)).trans hT
  have hhpos : 0 < T ^ (-(1 / 100000 : ℝ)) := Real.rpow_pos_of_pos hTpos _
  have hh1 : T ^ (-(1 / 100000 : ℝ)) ≤ 1 :=
    (Erdos287.mobius_smoothing_width_le hT).trans (by norm_num)
  rw [moebiusIntegrand_contour_shift χ hχ hTone hhpos hh1]
  apply (norm_verticalIntegral_moebiusIntegrand_le χ hχ hTpos hhpos hh1).trans
  have hpow (a : ℝ) (m : ℕ) : (T ^ a) ^ m = T ^ (a * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
  have hQ : (5000 * (q : ℝ)) ^ 140 ≤
      (5000 : ℝ) ^ 140 * T ^ (140 / 1000000 : ℝ) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (q : ℝ) ^ 140 ≤ (T ^ (1 / 1000000 : ℝ)) ^ 140 :=
           pow_le_pow_left₀ q.cast_nonneg hq _
         _ = T ^ (140 / 1000000 : ℝ) := by rw [hpow]; congr 1; ring
  have hinv : (T ^ (-(1 / 100000 : ℝ)))⁻¹ = T ^ (1 / 100000 : ℝ) := by
    rw [← Real.rpow_neg hTpos.le]
    congr 1
    ring
  have hK : (32 / T ^ (-(1 / 100000 : ℝ))) ^ 400 =
      (32 : ℝ) ^ 400 * T ^ (400 / 100000 : ℝ) := by
    rw [div_eq_mul_inv, mul_pow, hinv, hpow]
    congr 1
    ring
  rw [hK]
  calc
    _ ≤ 2 * T ^ (15 / 16 : ℝ) *
          ((5000 : ℝ) ^ 140 * T ^ (140 / 1000000 : ℝ)) *
          ((32 : ℝ) ^ 400 * T ^ (400 / 100000 : ℝ)) := by gcongr
    _ = (2 * (5000 : ℝ) ^ 140 * (32 : ℝ) ^ 400) *
          T ^ (15 / 16 + 400 / 100000 + 140 / 1000000 : ℝ) := by
      rw [Real.rpow_add hTpos, Real.rpow_add hTpos]
      ring
    _ ≤ (10 : ℝ) ^ 1200 *
          T ^ (15 / 16 + 400 / 100000 + 140 / 1000000 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hTpos.le _)
      norm_num
    _ ≤ T ^ (99 / 100 : ℝ) := Erdos287.mobius_left_line_budget hT

end Erdos287.Perron
