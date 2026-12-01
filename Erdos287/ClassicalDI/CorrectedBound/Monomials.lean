import Erdos287.ClassicalDI.CorrectedBound.Gain
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

def naturalGain (P₀ P : ℝ) : ℝ := min 1 ((P₀ / P) ^ 2)

theorem naturalGain_nonneg (P₀ P : ℝ) : 0 ≤ naturalGain P₀ P := by
  unfold naturalGain
  positivity

theorem natural_mass {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    P * naturalGain P₀ P ^ 2 ≤ P₀ := by
  have hg0 := naturalGain_nonneg P₀ P
  by_cases hh : P ≤ P₀
  · have hg : naturalGain P₀ P ≤ 1 := min_le_left _ _
    have hs : naturalGain P₀ P ^ 2 ≤ 1 := by nlinarith only [hg0, hg]
    exact ((mul_le_mul_of_nonneg_left hs hP.le).trans_eq (mul_one P)).trans hh
  have hr : P₀ / P ≤ 1 := (div_le_one hP).mpr (le_of_not_ge hh)
  have hr0 : 0 ≤ P₀ / P := div_nonneg hP₀.le hP.le
  have hs : (P₀ / P) ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
  unfold naturalGain
  rw [min_eq_right hs]
  calc
    _ = P₀ * (P₀ / P) ^ 3 := by field_simp
    _ ≤ P₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr) hP₀.le
    _ = _ := mul_one _

theorem classicalGain_sq_le {L V C : ℝ} (hL : 0 < L)
    (hV : 0 ≤ V) (hC : 0 ≤ C) :
    classicalGain L V C ^ 2 ≤ 1 + C * Real.sqrt V / L := by
  have hz : 0 ≤ C ^ 2 * V / L ^ 2 := by positivity
  have he : ((C ^ 2 * V / L ^ 2) ^ (1 / 4 : ℝ)) ^ 2 =
      C * Real.sqrt V / L := by
    rw [← Real.rpow_mul_natCast hz]
    norm_num only [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : 0 ≤ C ^ 2 * V),
      Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC, Real.sqrt_sq hL.le]
  unfold classicalGain
  by_cases hh : (C ^ 2 * V / L ^ 2) ^ (1 / 4 : ℝ) ≤ 1
  · rw [max_eq_left hh]
    norm_num only [one_pow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right (le_of_not_ge hh), he]
    linarith

theorem classicalGain_mono_C {L V C₁ C₂ : ℝ}
    (hV : 0 ≤ V) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    classicalGain L V C₁ ≤ classicalGain L V C₂ := by
  unfold classicalGain
  apply max_le_max_left
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₁ hC 2) hV) (sq_nonneg L)

/-- The factor two is the actual natural Fourier length 2VC/D. -/
theorem natural_prefactor_sq_le {U V P C D : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) :
    (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
      classicalGain (U * V) V C) ^ 2 ≤ 2 * nonzeroKSq U V C D := by
  have hmass := natural_mass (P₀ := 2 * V * C / D) (by positivity) hP
  have hgain := classicalGain_sq_le (mul_pos hU hV) hV.le hC.le
  have he :
      (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
        classicalGain (U * V) V C) ^ 2 =
      (D ^ 2 * U ^ 2 * V) *
        (P * naturalGain (2 * V * C / D) P ^ 2) *
          classicalGain (U * V) V C ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
    ring
  rw [he]
  calc
    _ ≤ (D ^ 2 * U ^ 2 * V) * (2 * V * C / D) *
        (1 + C * Real.sqrt V / (U * V)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hmass (by positivity)
      · exact hgain
      · positivity
      · positivity
    _ = _ := by
      unfold nonzeroKSq
      field_simp

theorem natural_physical_prefactor_sq_le {U V P C D : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) :
    (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
      classicalGain (U * V) V (C / (2 * Real.pi))) ^ 2 ≤
      2 * nonzeroKSq U V C D := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hCle : C / (2 * Real.pi) ≤ C :=
    (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      (le_mul_of_one_le_right hC.le hpi)
  have hpre : 0 ≤ D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P :=
    mul_nonneg (by positivity) (naturalGain_nonneg _ _)
  apply (pow_le_pow_left₀ (mul_nonneg hpre (classicalGain_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left
      (classicalGain_mono_C hV.le (by positivity) hCle) hpre) 2).trans
  exact natural_prefactor_sq_le hU hV hP hC hD

theorem two_windows_factor_le {U V P T : ℝ} (hU : 0 < U) (hV : 0 < V)
    (_hP : 0 ≤ P) (hT : 0 ≤ T) (hPL : P ≤ U * V) (hTL : T ≤ U * V) :
    (1 + P / (U * V)) * (1 + T / (U * V)) ≤ 4 := by
  have hp := (div_le_one (mul_pos hU hV)).mpr hPL
  have ht := (div_le_one (mul_pos hU hV)).mpr hTL
  nlinarith [div_nonneg _hP (mul_pos hU hV).le,
    div_nonneg hT (mul_pos hU hV).le]

end

end Erdos287.ClassicalDI.CorrectedBound
