import Erdos287.ClassicalDI.Parameters
import Erdos287.ThresholdBounds

/-! Symbolic comparisons for the fixed classical tail threshold. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount Erdos287.sieveDimension Erdos287.M26

theorem dimension_ge_26 : 26 ≤ ClassicalDI.sieveDimension := by
  have := ClassicalDI.sieveDimension_ge_145
  omega

theorem dimension_ge_legacy : Erdos287.sieveDimension ≤ ClassicalDI.sieveDimension := by
  have hp : (2 : ℕ) ^ 16000000 ≤ ClassicalDI.blockSize := by
    unfold ClassicalDI.blockSize
    exact (ClassicalDI.symbolicTwoPower 400000000000).property.2.2 16000000 (by decide)
  unfold Erdos287.sieveDimension ClassicalDI.sieveDimension ClassicalDI.groupCount
  exact Nat.mul_le_mul (by decide) hp

theorem dimension_threshold_exponent_le :
    1024 * ClassicalDI.sieveDimension ^ 8 ≤ 4096 * ClassicalDI.sieveDimension ^ 10 := by
  have hp := Nat.pow_le_pow_right ClassicalDI.sieveDimension_pos (by decide : 8 ≤ 10)
  omega

theorem dimension_threshold_le_M0 :
    thresholdForDimension ClassicalDI.sieveDimension ≤ ClassicalDI.M0 := by
  unfold thresholdForDimension ClassicalDI.M0
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) dimension_threshold_exponent_le)

private theorem dimension_threshold_mono {k l : ℕ} (h : k ≤ l) :
    thresholdForDimension k ≤ thresholdForDimension l := by
  unfold thresholdForDimension
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))

theorem legacy_M26_le_M0 : Erdos287.M26 ≤ ClassicalDI.M0 := by
  unfold Erdos287.M26
  exact (dimension_threshold_mono dimension_ge_legacy).trans dimension_threshold_le_M0

theorem M0_ge_100000 : 100000 ≤ ClassicalDI.M0 :=
  Erdos287.M26_ge_100000.trans legacy_M26_le_M0

theorem M0_pos : 0 < ClassicalDI.M0 := by have := M0_ge_100000; omega

theorem M0_cast_pos : (0 : ℝ) < ClassicalDI.M0 := by exact_mod_cast M0_pos

theorem one_lt_M0 : 1 < ClassicalDI.M0 := by have := M0_ge_100000; omega

theorem legacy_quarter_le {t : ℝ} (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (Erdos287.M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t := by
  apply le_trans _ ht
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast legacy_M26_le_M0) (by norm_num)

theorem pos_of_quarter_le {t : ℝ} (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    0 < t := Erdos287.pos_of_M26_quarter_le (legacy_quarter_le ht)

theorem one_le_log_of_quarter_le {t : ℝ}
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) : 1 ≤ Real.log t :=
  Erdos287.one_le_log_of_M26_quarter_le (legacy_quarter_le ht)

theorem log_M0 : Real.log (ClassicalDI.M0 : ℝ) =
    (2 : ℝ) ^ (4096 * ClassicalDI.sieveDimension ^ 10) * Real.log 2 := by
  unfold ClassicalDI.M0
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem log_lower_bound_of_quarter_le {t : ℝ}
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (4096 * ClassicalDI.sieveDimension ^ 10) * Real.log 2 / 4 ≤ Real.log t := by
  have h := Real.log_le_log (Real.rpow_pos_of_pos M0_cast_pos _) ht
  rw [Real.log_rpow M0_cast_pos, log_M0] at h
  linarith

theorem two_pow_le_log_of_quarter_le {e : ℕ} {t : ℝ}
    (he : e + 3 ≤ 4096 * ClassicalDI.sieveDimension ^ 10)
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) : (2 : ℝ) ^ e ≤ Real.log t := by
  have h := log_lower_bound_of_quarter_le ht
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog2
    (by positivity : (0 : ℝ) ≤ 2 ^ (4096 * ClassicalDI.sieveDimension ^ 10))
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
  rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num] at hp
  nlinarith only [h, hm, hp]

def spectralConstantNat : ℕ := 2 ^ (2 ^ (10 ^ 24))

noncomputable def spectralConstant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (10 ^ 24 : ℕ))

theorem spectralConstant_pos : 0 < spectralConstant := by
  unfold spectralConstant
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem one_le_spectralConstant : 1 ≤ spectralConstant := by
  unfold spectralConstant
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem log_spectralConstant : Real.log spectralConstant =
    (2 : ℝ) ^ (10 ^ 24) * Real.log 2 := by
  unfold spectralConstant
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

theorem spectral_exponent_le : 10 ^ 24 ≤ 3 * ClassicalDI.sieveDimension ^ 6 := by
  have hp := Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_left ClassicalDI.sieveDimension_ge_million 6)
  exact (by norm_num : 10 ^ 24 ≤ 3 * 1000000 ^ 6).trans hp

theorem log_spectralConstant_le : Real.log spectralConstant ≤
    (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6) := by
  rw [log_spectralConstant]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) hlog2).trans
    (pow_le_pow_right₀ (by norm_num) spectral_exponent_le)

end Erdos287.ClassicalDI.Threshold
