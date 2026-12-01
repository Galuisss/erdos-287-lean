import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.CommonScale
import Erdos287.PreSieve

/-! The closed common-scale inequality, including the fixed classical spectral constant. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount spectralConstant spectralConstantNat

theorem doubled_dimension_exponent_le :
    1024 * (2 * ClassicalDI.sieveDimension) ^ 8 ≤
      4096 * ClassicalDI.sieveDimension ^ 10 := by
  have hk : 8 ≤ ClassicalDI.sieveDimension := by have := dimension_ge_26; omega
  have hk2 : 64 ≤ ClassicalDI.sieveDimension ^ 2 := by
    exact (by norm_num : 64 = 8 ^ 2).le.trans (Nat.pow_le_pow_left hk 2)
  have hm := Nat.mul_le_mul_right (ClassicalDI.sieveDimension ^ 8) hk2
  have hbudget : 64 * ClassicalDI.sieveDimension ^ 8 ≤ ClassicalDI.sieveDimension ^ 10 := by
    convert hm using 1 <;> ring
  calc
    1024 * (2 * ClassicalDI.sieveDimension) ^ 8 =
        4096 * (64 * ClassicalDI.sieveDimension ^ 8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4096 hbudget

theorem doubled_dimension_log_lower {t : ℝ}
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (1024 * (2 * ClassicalDI.sieveDimension) ^ 8 - 3) ≤ Real.log t := by
  apply two_pow_le_log_of_quarter_le _ ht
  have hp : 1 ≤ (2 * ClassicalDI.sieveDimension) ^ 8 :=
    Nat.succ_le_of_lt (pow_pos (by have := ClassicalDI.sieveDimension_pos; omega) _)
  have := doubled_dimension_exponent_le
  omega

theorem common_scale_bound {t C : ℝ}
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) (hC0 : 0 ≤ C)
    (hC : C ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6 + 1)) :
    (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) *
      (C + Real.log (2 + Real.log t)) ≤ (Real.log t) ^ (1 / 1000 : ℝ) := by
  have hk := dimension_ge_26
  have hp : 1 ≤ ClassicalDI.sieveDimension ^ 6 :=
    Nat.succ_le_of_lt (pow_pos ClassicalDI.sieveDimension_pos _)
  have hexp : 3 * ClassicalDI.sieveDimension ^ 6 + 1 ≤
      3 * (2 * ClassicalDI.sieveDimension) ^ 6 := by
    have heq : (2 * ClassicalDI.sieveDimension) ^ 6 = 64 * ClassicalDI.sieveDimension ^ 6 := by ring
    rw [heq]
    omega
  have hC' : C ≤ (2 : ℝ) ^ (3 * (2 * ClassicalDI.sieveDimension) ^ 6) :=
    hC.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hcommon := Erdos287.common_scale_bound_of_dyadic_lower
    (2 * ClassicalDI.sieveDimension) (by omega) (doubled_dimension_log_lower ht) hC'
  have hcoeff : (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) ≤
      (2 : ℝ) ^ ((2 * ClassicalDI.sieveDimension) ^ 8 + 4) := by
    apply pow_le_pow_right₀ (by norm_num)
    have := Nat.pow_le_pow_left (by omega : ClassicalDI.sieveDimension ≤ 2 * ClassicalDI.sieveDimension) 8
    omega
  have hv := one_le_log_of_quarter_le ht
  have hlog : 0 ≤ Real.log (2 + Real.log t) := Real.log_nonneg (by linarith)
  exact (mul_le_mul_of_nonneg_right hcoeff (add_nonneg hC0 hlog)).trans hcommon

theorem common_scale_preSieve {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (ClassicalDI.sieveDimension ^ 10)) {t : ℝ}
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) *
      (Real.log ((10 : ℝ) ^ 100 * D *
        preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D * ClassicalDI.sieveDimension) +
       Real.log spectralConstant + Real.log (2 + Real.log t)) ≤
      (Real.log t) ^ (1 / 1000 : ℝ) := by
  have hpre := log_preSieve_budget dimension_ge_26 hD hDbound
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D := by
    exact_mod_cast preSieveModulus_pos (preSieveCutoff ClassicalDI.sieveDimension) D
  have hk1 : (1 : ℝ) ≤ ClassicalDI.sieveDimension := by
    exact_mod_cast ClassicalDI.sieveDimension_pos
  have hbase : (1 : ℝ) ≤ (10 : ℝ) ^ 100 * D *
      preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D * ClassicalDI.sieveDimension := by
    have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 100 := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h10 hD1) hW1) hk1
  apply common_scale_bound ht
  · exact add_nonneg (Real.log_nonneg hbase) (Real.log_nonneg one_le_spectralConstant)
  · calc
      _ ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6) +
          (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6) := add_le_add hpre log_spectralConstant_le
      _ = (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6 + 1) := by rw [pow_succ]; ring

theorem common_scale_for_maximum {M t : ℝ} (hM : (ClassicalDI.M0 : ℝ) ≤ M)
    (ht : M ^ (1 / 4 : ℝ) ≤ t) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : C ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6 + 1)) :
    (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) *
      (C + Real.log (2 + Real.log t)) ≤ (Real.log t) ^ (1 / 1000 : ℝ) :=
  common_scale_bound ((Real.rpow_le_rpow M0_cast_pos.le hM (by norm_num)).trans ht) hC0 hC

end Erdos287.ClassicalDI.Threshold
