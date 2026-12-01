import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.SquareMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients actualDensityLabels retainedAuxiliaryRoots actualDensityModulus actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualShared_root_norm_mass_M26 {H : ℕ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ 3000000000000000000)
    (hS : S ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) (hs : 0 < short) (hsN : (short : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ i : ActualDensityRoot A e N S T short, ‖actualPairCarrierRootWeight P hN f i‖) ≤ N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hp (i : ActualDensityRoot A e N S T short) :
      ‖actualPairCarrierRootWeight P hN f i‖ ≤
        N ^ (11 / 20 : ℝ) * (‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) := by
    by_cases hi : actualPairCarrierRootWeight P hN f i = 0
    · simp only [hi, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hN0.le _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    have hq := actualDensityModulus_bound_of_pairWeight_ne_zero hN hD P hP f i hi
    have hφ : (0 : ℝ) < (actualDensityModulus i).totient := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (actualDensityModulus i))
    have hφq : ((actualDensityModulus i).totient : ℝ) ≤ N ^ (11 / 20 : ℝ) :=
      (show ((actualDensityModulus i).totient : ℝ) ≤ (actualDensityModulus i : ℝ) by
        exact_mod_cast Nat.totient_le (actualDensityModulus i)).trans hq
    calc
      _ = (‖actualPairCarrierRootWeight P hN f i‖ / (actualDensityModulus i).totient) *
          (actualDensityModulus i).totient := (div_mul_cancel₀ _ hφ.ne').symm
      _ ≤ (‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) * N ^ (11 / 20 : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right (actualSharedPairWeight_norm_le_density P hN f i) hφ.le)
          hφq (Nat.cast_nonneg _) (div_nonneg (norm_nonneg _) hφ.le)
      _ = _ := by ring
  calc
    _ ≤ N ^ (11 / 20 : ℝ) * ∑ i : ActualDensityRoot A e N S T short,
        ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => hp i
    _ ≤ N ^ (11 / 20 : ℝ) * (N ^ (4 / (10 : ℝ) ^ 18) / short) :=
      mul_le_mul_of_nonneg_left
        (actualDensityRoot_totient_short_M26 hN f hf hH hS hT short hs hsN) (Real.rpow_nonneg hN0.le _)
    _ ≤ N ^ (11 / 20 : ℝ) * N ^ (4 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg hN0.le _)
        (by exact_mod_cast hs : (1 : ℝ) ≤ short)) (Real.rpow_nonneg hN0.le _)
    _ = N ^ (11 / 20 + 4 / (10 : ℝ) ^ 18) := (Real.rpow_add hN0 _ _).symm
    _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = N := Real.rpow_one N

end
end Erdos287.PairPrimeMoment
