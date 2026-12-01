import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.Rescale
import Erdos287.RootDistributionReduction.GammaDispersion.MeanGlobal

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ} {s : ℕ}

theorem actualSharedPairWeight_norm_le_density (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N Aux T s) :
    ‖actualPairCarrierRootWeight P hN f i‖ ≤ ‖actualDensityWeight hN f i‖ := by
  unfold actualPairCarrierRootWeight
  split_ifs
  · rfl
  · simp only [norm_zero]
    exact norm_nonneg _

theorem actualDensityModulus_bound_of_pairWeight_ne_zero
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (i : ActualDensityRoot A e N Aux T s)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0) :
    (actualDensityModulus i : ℝ) ≤ N ^ (11 / 20 : ℝ) := by
  have hp : (i.1.val.2 * s, i.1.val.1) ∈ P := by
    by_contra hp
    apply hi
    simp only [actualPairCarrierRootWeight, ite_eq_right hp]
  have hh := canonical_prime_modulus_le_small_power_M26 A e hD hN
    (actualDensityLabel_good i.1).2.2.1 (hP _ hp)
  simpa only [actualDensityModulus] using hh

def actualSharedRootTotientSquareMass (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) : ℝ :=
  ∑ i : ActualDensityRoot A e N Aux T s,
    ‖actualPairCarrierRootWeight P hN f i‖ * totientDivisorSquare (actualDensityModulus i)

theorem actualSharedRootTotientSquareMass_M26 {H : ℕ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ 3000000000000000000)
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) (hs : 0 < s) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ)) :
    actualSharedRootTotientSquareMass (A := A) (e := e) (Aux := Aux) (T := T) (s := s) P hN f ≤
      N ^ (5 / (10 : ℝ) ^ 18) / s := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hpoint (i : ActualDensityRoot A e N Aux T s) :
      ‖actualPairCarrierRootWeight P hN f i‖ * totientDivisorSquare (actualDensityModulus i) ≤
        N ^ (1 / (10 : ℝ) ^ 18) * (‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) := by
    by_cases hi : actualPairCarrierRootWeight P hN f i = 0
    · simp only [hi, norm_zero, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    have hq := actualDensityModulus_bound_of_pairWeight_ne_zero hN hD P hP f i hi
    have hq3 : (actualDensityModulus i : ℝ) ≤ N ^ (3 : ℕ) := by
      apply hq.trans
      rw [← Real.rpow_natCast N 3]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hτ : ((actualDensityModulus i).divisors.card : ℝ) ^ (2 : ℕ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
      divisor_pow_le_tiny_rpow_M26 hN (NeZero.pos _) hq3
        ((by norm_num : 2 ≤ 26).trans sieveDimension_ge_26)
    calc
      _ = (‖actualPairCarrierRootWeight P hN f i‖ * ((actualDensityModulus i).divisors.card : ℝ) ^ (2 : ℕ)) /
          (actualDensityModulus i).totient := by unfold totientDivisorSquare; ring
      _ ≤ (‖actualDensityWeight hN f i‖ * N ^ (1 / (10 : ℝ) ^ 18)) / (actualDensityModulus i).totient :=
        div_le_div_of_nonneg_right (mul_le_mul (actualSharedPairWeight_norm_le_density P hN f i) hτ
          (by positivity) (norm_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ i : ActualDensityRoot A e N Aux T s,
        N ^ (1 / (10 : ℝ) ^ 18) * (‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) :=
      sum_le_sum fun i hi ↦ hpoint i
    _ = N ^ (1 / (10 : ℝ) ^ 18) * ∑ i : ActualDensityRoot A e N Aux T s,
        ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient := (mul_sum _ _ _).symm
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (4 / (10 : ℝ) ^ 18) / s) :=
      mul_le_mul_of_nonneg_left (actualDensityRoot_totient_short_M26 hN f hf hH hAux hT s hs hsN) (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← Real.rpow_add hN0]; congr 2; ring

end

end Erdos287.PairPrimeMoment
