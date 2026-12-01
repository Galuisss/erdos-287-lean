import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.SupportedCarrier
import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Dyadic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualTail
import Erdos287.RootDistributionReduction.ActualSmallArgument

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26 DICutoff.order

 def typeIPairDyadicPrimeModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock mainBlock : ℕ) : ℕ :=
  gammaAuxModulus A e (2 ^ (auxBlock + 1)) * 2 ^ (mainBlock + 1)

 def typeIPairDyadicFirstHeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N M : ℝ) (auxBlock mainBlock : ℕ) : ℝ :=
  typeIPowerHeight N M (typeIPairDyadicPrimeModulus A e auxBlock mainBlock)

 theorem gammaBeyondBVInterval_primeModulus_le_pair_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock q aux : ℕ)
    (hp : (q, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) :
    A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) ≤
        typeIPairDyadicPrimeModulus A e auxBlock mainBlock := by
  have hh := (mem_gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock q aux).mp hp
  have hq : q ≤ 2 ^ (mainBlock + 1) :=
    (mem_Ioc.mp hh.1).2.trans ((min_le_right _ _).trans (Nat.sub_le _ _))
  have ha : aux ≤ 2 ^ (auxBlock + 1) := by
    have hx := (lt_dyadicUpper aux).le
    simpa only [(mem_filter.mp hh.2.1).2, dyadicUpper] using hx
  unfold typeIPairDyadicPrimeModulus gammaAuxModulus combinedBVModulus
  simp only [mul_one]
  simpa only [mul_assoc] using Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)) hq

 theorem gammaBeyondBVInterval_primeModulus_le_cube_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock q aux : ℕ)
    (hp : (q, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) :
    ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hh := (mem_gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock q aux).mp hp
  have hmain := (mem_Ioc.mp hh.1).2
  have hup : gammaMainUpper N mainBlock ≤ ⌊N ^ (27 / 50 : ℝ)⌋₊ :=
    (min_le_left _ _).trans (min_le_left _ _)
  apply canonical_prime_modulus_le_cube_M26 A e hD hN
    (retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) (mem_filter.mp hh.2.1).1).2
  exact (show (q : ℝ) ≤ ⌊N ^ (27 / 50 : ℝ)⌋₊ by exact_mod_cast hmain.trans hup).trans
    ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)).trans_eq (Real.rpow_one N)))

 theorem gammaBeyondBVInterval_firstHeight_le_pair_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (auxBlock mainBlock q aux : ℕ)
    (hp : (q, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) :
    typeIPowerHeight N M (((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) : ℕ) : ℝ)) ≤
        typeIPairDyadicFirstHeight A e N M auxBlock mainBlock := by
  apply typeIPowerHeight_mono_modulus (pos_of_M26_quarter_le hN).le hM
  exact_mod_cast gammaBeyondBVInterval_primeModulus_le_pair_dyadic A e N hN auxBlock mainBlock q aux hp

end

end Erdos287.PairPrimeMoment
