import Erdos287.SpectralProbe.ExceptionalBalance

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

def classicalGain (L V C : ℝ) : ℝ :=
  max 1 ((C ^ 2 * V / L ^ 2) ^ (1 / 4 : ℝ))

theorem classicalGain_nonneg (L V C : ℝ) : 0 ≤ classicalGain L V C :=
  zero_le_one.trans (le_max_left _ _)

theorem classical_gain_ratio {L l V C P T Y : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hT : 0 < T) (hl : L ≤ l)
    (hscale : Y ^ 2 * P * T = C ^ 2 * V * L) :
    Y ^ 2 / ((L ^ 2 / P) * max 1 (l / T)) ≤ C ^ 2 * V / L ^ 2 := by
  have hB : L / T ≤ max 1 (l / T) :=
    (div_le_div_of_nonneg_right hl hT.le).trans (le_max_right _ _)
  have hh := div_le_div_of_nonneg_left (sq_nonneg Y)
    (mul_pos (div_pos (sq_pos_of_pos hL) hP) (div_pos hL hT))
    (mul_le_mul_of_nonneg_left hB (div_pos (sq_pos_of_pos hL) hP).le)
  apply hh.trans_eq
  calc
    _ = (Y ^ 2 * P * T) / (L ^ 2 * L) := by field_simp
    _ = _ := by rw [hscale]; field_simp

theorem classical_gain_balance {L l V C P T Y : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hT : 0 < T) (hl : L ≤ l)
    (hscale : Y ^ 2 * P * T = C ^ 2 * V * L) :
    (max 1 (Y ^ 2 / ((L ^ 2 / P) * max 1 (l / T)))) ^ (1 / 4 : ℝ) ≤
      classicalGain L V C := by
  have hr := classical_gain_ratio hL hP hT hl hscale
  apply (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
    (max_le_max_left 1 hr) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
  by_cases h : C ^ 2 * V / L ^ 2 ≤ 1
  · rw [max_eq_left h, Real.one_rpow]
    exact le_max_left _ _
  · rw [max_eq_right (le_of_not_ge h)]
    exact le_max_right _ _

theorem exceptional_growth_balance {L l V C P T Y r : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hT : 0 < T) (hY : 0 < Y) (hl : L ≤ l)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hscale : Y ^ 2 * P * T = C ^ 2 * V * L) :
    Y ^ (2 * r) ≤ classicalGain L V C *
      (L ^ 2 / P) ^ r * (max 1 (l / T)) ^ r := by
  apply (SpectralProbe.exceptional_growth_balance hY
    (div_pos (sq_pos_of_pos hL) hP)
    (zero_lt_one.trans_le (le_max_left _ _)) hr0 hr).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (classical_gain_balance hL hP hT hl hscale)
    (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

/-- The corrected final term is retained in the literal five-parameter DI quantity. -/
def correctedKSq (U V W C D : ℝ) : ℝ :=
  C * V * (U * V + W) * (C + D * U) +
    C ^ 2 * D * V * Real.sqrt ((U * V + W) * U) + D ^ 2 * W * U

def nonzeroKSq (U V C D : ℝ) : ℝ :=
  C * D * U ^ 2 * V ^ 2 + C ^ 2 * D * U * V * Real.sqrt V

theorem correctedKSq_nonneg {U V W C D : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ correctedKSq U V W C D := by
  unfold correctedKSq
  positivity

theorem nonzeroKSq_add_correction_le {U V W C D : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    nonzeroKSq U V C D + D ^ 2 * W * U ≤ correctedKSq U V W C D := by
  have hfirst : C * D * U ^ 2 * V ^ 2 ≤
      C * V * (U * V + W) * (C + D * U) := by
    calc
      _ = (C * V) * (U * V) * (D * U) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW)
          (mul_nonneg hC hV)) (le_add_of_nonneg_left hC)
        (mul_nonneg hD hU) (by positivity)
  have hsqrt : U * Real.sqrt V ≤ Real.sqrt ((U * V + W) * U) := by
    have hs : Real.sqrt (U ^ 2 * V) = U * Real.sqrt V := by
      rw [Real.sqrt_mul (sq_nonneg U), Real.sqrt_sq hU]
    rw [← hs]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsecond := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ C ^ 2 * D * V by positivity)
  unfold correctedKSq nonzeroKSq
  nlinarith

end

end Erdos287.ClassicalDI.CorrectedBound
