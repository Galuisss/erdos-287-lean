import Erdos287.RootDistributionReduction.CanonicalUnitCenter
import Erdos287.RootDistributionReduction.CombinedBVConnection

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment

attribute [local irreducible] sieveDimension M26

def canonicalWeightedUnitPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) : ℂ :=
  ∑ q ∈ Q, w q * canonicalRetainedUnitPrefixError A e N hN q (A.primeForm (e (.inl 0)) L) t

def canonicalWeightedPrincipalPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) : ℂ :=
  ∑ q ∈ Q, w q * canonicalRetainedPrincipalPrefixError A e N hN q (A.primeForm (e (.inl 0)) L) t

theorem canonicalWeightedPrefixError_unit_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) :
    canonicalWeightedPrefixError A e N hN L Q w t =
      canonicalWeightedUnitPrefix A e N hN L Q w t + canonicalWeightedPrincipalPrefix A e N hN L Q w t := by
  simp only [canonicalWeightedPrefixError, canonicalWeightedUnitPrefix, canonicalWeightedPrincipalPrefix,
    canonicalRetainedPrefixError_unit_center, mul_add, sum_add_distrib]

def canonicalRemainingUnitPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedUnitPrefix A e N hN L
    ((fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q)) (actualRhoTwoStageCoefficient A e N hN L R) t -
      (actualTwoStageMain A e N hN L R : ℂ) *
        canonicalWeightedUnitPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

def canonicalRemainingPrincipalError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrincipalPrefix A e N hN L
    ((fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q)) (actualRhoTwoStageCoefficient A e N hN L R) t -
      (actualTwoStageMain A e N hN L R : ℂ) *
        canonicalWeightedPrincipalPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

/-- The original remaining S2 functional is exactly the genuine unit-class
HB error plus its explicit principal-character correction. -/
theorem canonicalRemainingPrimeError_unit_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) :
    canonicalRemainingPrimeError A e N hN L R t = canonicalRemainingUnitPrimeError A e N hN L R t +
      canonicalRemainingPrincipalError A e N hN L R t := by
  unfold canonicalRemainingPrimeError canonicalRemainingUnitPrimeError canonicalRemainingPrincipalError
  rw [canonicalWeightedPrefixError_unit_center, canonicalWeightedPrefixError_unit_center]
  ring

end

end Erdos287.PairPrimeMoment
