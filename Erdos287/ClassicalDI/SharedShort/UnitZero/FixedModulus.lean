import Erdos287.ClassicalDI.Dispersion.SharedSource
import Erdos287.ClassicalDI.Dispersion.TemplateScale

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem fixed_modulus_log_budget (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (i : Fin sieveDimension) :
    Real.log (Dispersion.zeroModeFixedModulus A i) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) := by
  have hAiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hW : (0 : ℝ) < SieveModel.modulus A := by
    exact_mod_cast SieveModel.modulus_pos A
  have hD0 : (0 : ℝ) < A.modulus := by exact_mod_cast A.modulus_pos
  have hk1 : (1 : ℝ) ≤ sieveDimension := by
    exact_mod_cast (show 1 ≤ sieveDimension by have hh := Threshold.dimension_ge_26; omega)
  have hbig : 1 ≤ (10 : ℝ) ^ (100 : ℕ) * sieveDimension :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk1
  have hbound : (Dispersion.zeroModeFixedModulus A i : ℝ) ≤
      (10 : ℝ) ^ (100 : ℕ) * A.modulus * SieveModel.modulus A * sieveDimension := by
    calc
      _ = (A.primeSlopes i : ℝ) * SieveModel.modulus A := by
        simp only [Dispersion.zeroModeFixedModulus, Nat.cast_mul]
      _ ≤ (A.modulus : ℝ) * SieveModel.modulus A :=
        mul_le_mul_of_nonneg_right hAiD hW.le
      _ ≤ ((10 : ℝ) ^ (100 : ℕ) * sieveDimension) *
          ((A.modulus : ℝ) * SieveModel.modulus A) :=
        le_mul_of_one_le_left (mul_nonneg hD0.le hW.le) hbig
      _ = _ := by ring
  exact (Real.log_le_log (by exact_mod_cast Dispersion.zeroModeFixedModulus_pos A i) hbound).trans
    (log_preSieve_budget Threshold.dimension_ge_26 A.modulus_pos hD)


end
end Erdos287.ClassicalDI.SharedShort.UnitZero
