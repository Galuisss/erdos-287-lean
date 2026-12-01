import Erdos287.ClassicalDI.NonSpectral.Centering

namespace Erdos287.ClassicalDI.NonSpectral.Principal

noncomputable section

open Finset SieveModel Dispersion

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def canonicalWeightedUnitPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) : ℂ :=
  ∑ q ∈ Q, w q * canonicalRetainedUnitPrefixError A e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q (A.primeForm (e (.inl 0)) L) t

def canonicalWeightedPrincipalPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) : ℂ :=
  ∑ q ∈ Q, w q * canonicalRetainedPrincipalPrefixError A e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q (A.primeForm (e (.inl 0)) L) t

theorem canonicalWeightedPrefixError_unit_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) :
    canonicalWeightedPrefixError A e N hN L Q w t =
      canonicalWeightedUnitPrefix A e N hN L Q w t + canonicalWeightedPrincipalPrefix A e N hN L Q w t := by
  simp only [canonicalWeightedPrefixError, canonicalWeightedUnitPrefix, canonicalWeightedPrincipalPrefix,
    canonicalRetainedPrefixError_unit_center, mul_add, sum_add_distrib]

def canonicalRemainingPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrefixError A e N hN L (fusedSieveCarrier N) (gammaLargeCoefficient A e N hN L R) t -
    (actualMain A e N hN L R : ℂ) *
      canonicalWeightedPrefixError A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

def canonicalRemainingPrincipalError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrincipalPrefix A e N hN L (fusedSieveCarrier N) (gammaLargeCoefficient A e N hN L R) t -
    (actualMain A e N hN L R : ℂ) *
      canonicalWeightedPrincipalPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

def canonicalRhoUnitPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  (actualMain A e N hN L R : ℂ) *
    canonicalWeightedUnitPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

def canonicalRemainingUnitPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalGammaLargeUnitPrimeError A e N hN L R t - canonicalRhoUnitPrimeError A e N hN L R t

theorem canonicalRemainingPrimeError_unit_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) :
    canonicalRemainingPrimeError A e N hN L R t = canonicalRemainingUnitPrimeError A e N hN L R t +
      canonicalRemainingPrincipalError A e N hN L R t := by
  unfold canonicalRemainingPrimeError canonicalRemainingUnitPrimeError canonicalRemainingPrincipalError
    canonicalRhoUnitPrimeError
  rw [canonicalWeightedPrefixError_unit_center, canonicalWeightedPrefixError_unit_center]
  change canonicalWeightedUnitPrefix A e N hN L (fusedSieveCarrier N) (gammaLargeCoefficient A e N hN L R) t +
      canonicalWeightedPrincipalPrefix A e N hN L (fusedSieveCarrier N) (gammaLargeCoefficient A e N hN L R) t -
      (actualMain A e N hN L R : ℂ) *
        (canonicalWeightedUnitPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t +
          canonicalWeightedPrincipalPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t) = _
  change _ = canonicalWeightedUnitPrefix A e N hN L (fusedSieveCarrier N) (gammaLargeCoefficient A e N hN L R) t -
      (actualMain A e N hN L R : ℂ) * canonicalWeightedUnitPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t + _
  ring

end
end Erdos287.ClassicalDI.NonSpectral.Principal
