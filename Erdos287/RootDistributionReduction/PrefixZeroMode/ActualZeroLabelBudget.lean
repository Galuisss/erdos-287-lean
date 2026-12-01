import Erdos287.RootDistributionReduction.PrefixZeroMode.ZeroLabelBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

def zeroModeFixedModulus (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension) : ℕ :=
  A.primeSlopes i * preSieveModulus (preSieveCutoff sieveDimension) A.modulus

theorem zeroModeFixedModulus_pos (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension) :
    0 < zeroModeFixedModulus A i := Nat.mul_pos (A.primeSlopes_pos i) (preSieveModulus_pos _ _)

theorem zeroModeFixedModulus_log_budget (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (i : Fin sieveDimension) :
    Real.log (zeroModeFixedModulus A i) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) := by
  have hAiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hW : (0 : ℝ) < preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by
    exact_mod_cast preSieveModulus_pos (preSieveCutoff sieveDimension) A.modulus
  have hD0 : (0 : ℝ) < A.modulus := by exact_mod_cast A.modulus_pos
  have hk1 : (1 : ℝ) ≤ sieveDimension := by
    exact_mod_cast (show 1 ≤ sieveDimension by have hh := sieveDimension_ge_26; omega)
  have hbig : 1 ≤ (10 : ℝ) ^ (100 : ℕ) * sieveDimension :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk1
  have hbound : (zeroModeFixedModulus A i : ℝ) ≤
      (10 : ℝ) ^ (100 : ℕ) * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension := by
    calc
      _ = (A.primeSlopes i : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by
        simp only [zeroModeFixedModulus, Nat.cast_mul]
      _ ≤ (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus :=
        mul_le_mul_of_nonneg_right hAiD hW.le
      _ ≤ ((10 : ℝ) ^ (100 : ℕ) * sieveDimension) *
          ((A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) :=
        le_mul_of_one_le_left (mul_nonneg hD0.le hW.le) hbig
      _ = _ := by ring
  exact (Real.log_le_log (by exact_mod_cast zeroModeFixedModulus_pos A i) hbound).trans
    (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD)

theorem actual_zeroModeDivisorLabelMass_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (i : Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (S A₁ A₂ R₁ R₂ J : ℕ) (hJ : J ≤ sieveDimension)
    (hS : (S : ℝ) ≤ N ^ (3 : ℕ)) (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ))
    (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ)) (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
      zeroModeDivisorLabelMass (zeroModeFixedModulus A i) S A₁ A₂ R₂ (sieveDimension + 2) J (2 * J + 3) ≤
        Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / zeroModeFixedModulus A i :=
  zeroModeDivisorLabelMass_M26 hN _ S A₁ A₂ R₁ R₂ J (zeroModeFixedModulus_pos A i)
    (zeroModeFixedModulus_log_budget A hD i) hJ hS hA₁ hA₂ hR₁ hR₂

end

end Erdos287.PairPrimeMoment
