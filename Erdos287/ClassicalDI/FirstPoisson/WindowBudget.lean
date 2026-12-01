import Erdos287.ClassicalDI.FirstPoisson.Weighted
import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.JointBudget

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order ClassicalDI.M0 Erdos287.M26

theorem plainWindow_weighted_l1 {N X Z : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y)
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratio : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (w : ℕ) (hw : w ≤ 28) :
    (∫ t : ℝ, (1 + |t|) ^ w * ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hX hZ)) t‖) ≤
      N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN' := Threshold.legacy_quarter_le hN
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN').le
  let f := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hX hZ
  let A := 2 * N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A := by
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    have h0 := typeILogWindowSchwartz_derivative_l1_M26 hN' Y hY hX hZ hXZ hratio hZY 0 (by omega)
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, zero_add] at h0
    apply h0.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (w + 2))
        (show 0 ≤ typeISmoothingExponent by norm_num [typeISmoothingExponent])
      linarith)
  have hv (t : ℝ) : |t| ^ (w + 2) * ‖(𝓕 f) t‖ ≤ A :=
    (schwartz_fourier_weighted_bound f (w + 2) t).trans
      (typeILogWindowSchwartz_derivative_l1_M26 hN' Y hY hX hZ hXZ hratio hZY (w + 2) (by omega))
  have hc : (2 : ℝ) ^ (w + 2) * Real.pi ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show w + 2 ≤ 30 by omega)) Real.pi_nonneg)
    apply le_trans (by linarith only [Real.pi_lt_four] : (2 : ℝ) ^ 30 * Real.pi ≤ 2 ^ 32)
    apply le_trans _ (regular_polylog_budget_M26 hN' (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [log_scale_lower_M26 hN']
  calc
    _ ≤ (2 : ℝ) ^ (w + 1) * A * Real.pi := fourier_weighted_l1_bound f w hb hv
    _ ≤ N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) *
        N ^ (1 / (10 : ℝ) ^ 18) := by
      have hh := mul_le_mul_of_nonneg_left hc
        (Real.rpow_nonneg hN0.le (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))
      dsimp only [A]
      have hpow : (2 : ℝ) ^ (w + 2) = 2 ^ (w + 1) * 2 := by
        rw [show w + 2 = (w + 1) + 1 by omega, pow_succ]
      rw [hpow] at hh
      nlinarith only [hh]
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem hbWindow_derivative_l1 {N : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M L R : ℕ)
    (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (j i e : ℕ) (he : e ≤ 30) :
    (∫ t : ℝ, ‖iteratedDeriv e (typeIHBLogWindowSchwartz DICutoff.order
      (L := (L : ℝ)) (R := (R : ℝ))
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
      (by exact_mod_cast hL) (by exact_mod_cast hR) j i : ℝ → ℂ) t‖) ≤
      2 * N ^ ((e : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
  have hN' := Threshold.legacy_quarter_le hN
  unfold typeIHBLogWindowSchwartz
  split_ifs
  · exact typeILogWeightedWindowSchwartz_derivative_l1_M26 hN' M L R hM hL hR hLR hratio hRM hRN e he
  · apply (typeILogWindowSchwartz_derivative_l1_M26 hN' M hM (by exact_mod_cast hL)
      (by exact_mod_cast hR) (by exact_mod_cast hLR) (by exact_mod_cast hratio) hRM e he).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN').le (by linarith)) (by norm_num)

theorem hbWindow_weighted_l1 {N : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M L R : ℕ)
    (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (j i w : ℕ) (hw : w ≤ 28) :
    (∫ t : ℝ, (1 + |t|) ^ w * ‖(𝓕 (typeIHBLogWindowSchwartz DICutoff.order
      (L := (L : ℝ)) (R := (R : ℝ))
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
      (by exact_mod_cast hL) (by exact_mod_cast hR) j i)) t‖) ≤
      N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 4 / (10 : ℝ) ^ 18) := by
  have hN' := Threshold.legacy_quarter_le hN
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN').le
  let f := typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
    (typeILongWidth_pos hN0 (M := M) hM) (by exact_mod_cast hL) (by exact_mod_cast hR) j i
  let A := 2 * N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18)
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A := by
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    have h0 := hbWindow_derivative_l1 hN M L R hM hL hR hLR hratio hRM hRN j i 0 (by omega)
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, zero_add] at h0
    apply h0.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by
        have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (w + 2))
          (show 0 ≤ typeISmoothingExponent by norm_num [typeISmoothingExponent])
        linarith)) (by norm_num)
  have hv (t : ℝ) : |t| ^ (w + 2) * ‖(𝓕 f) t‖ ≤ A :=
    (schwartz_fourier_weighted_bound f (w + 2) t).trans
      (hbWindow_derivative_l1 hN M L R hM hL hR hLR hratio hRM hRN j i (w + 2) (by omega))
  have hc : (2 : ℝ) ^ (w + 2) * Real.pi ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show w + 2 ≤ 30 by omega)) Real.pi_nonneg)
    apply le_trans (by linarith only [Real.pi_lt_four] : (2 : ℝ) ^ 30 * Real.pi ≤ 2 ^ 32)
    apply le_trans _ (regular_polylog_budget_M26 hN' (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [log_scale_lower_M26 hN']
  calc
    _ ≤ (2 : ℝ) ^ (w + 1) * A * Real.pi := fourier_weighted_l1_bound f w hb hv
    _ ≤ N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) *
        N ^ (1 / (10 : ℝ) ^ 18) := by
      have hh := mul_le_mul_of_nonneg_left hc
        (Real.rpow_nonneg hN0.le (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18))
      dsimp only [A]
      have hpow : (2 : ℝ) ^ (w + 2) = 2 ^ (w + 1) * 2 := by
        rw [show w + 2 = (w + 1) + 1 by omega, pow_succ]
      rw [hpow] at hh
      nlinarith only [hh]
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end
end Erdos287.ClassicalDI.FirstPoisson
