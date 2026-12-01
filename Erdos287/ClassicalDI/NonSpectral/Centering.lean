import Erdos287.ClassicalDI.Dispersion.Abel
import Erdos287.ClassicalDI.Dispersion.GammaCore
import Erdos287.RootDistributionReduction.CanonicalSignedCenter

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open SinglePrimeMoment SieveModel Dispersion Finset
open Erdos287.PairPrimeMoment (normalizedMangoldt finiteAbelTransform canonicalWindowLogMass)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def canonicalWeightedPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) : ℂ :=
  ∑ q ∈ Q, w q * canonicalRetainedPrefixError A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q (A.primeForm (e (.inl 0)) L) t

def canonicalWeightedMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (Q : Finset ℕ) (w : ArithmeticFunction ℂ) : ℂ :=
  ∑ q ∈ Q, w q * canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q

theorem canonical_weighted_prefix_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (t : ℕ) :
    (∑ q ∈ Q, w q * retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L q t) =
      canonicalWeightedPrefixError A e N hN L Q w t +
        (((t : ℝ) - A.primeForm (e (.inl 0)) L : ℝ) : ℂ) * canonicalWeightedMain A e N hN Q w := by
  simp_rw [retainedDivisorPrimePrefix_eq_canonical_center, mul_add, sum_add_distrib]
  unfold canonicalWeightedPrefixError canonicalWeightedMain
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  ring

def canonicalSignedMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℂ :=
  canonicalWeightedMain A e N hN (fusedSieveCarrier N) (actualRhoTwoStageCoefficient A e N hN L R) -
    (actualMain A e N hN L R : ℂ) * canonicalWeightedMain A e N hN (rhoSieveCarrier N) (actualRhoCoefficient A N)

def canonicalSignedPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrefixError A e N hN L (fusedSieveCarrier N) (actualRhoTwoStageCoefficient A e N hN L R) t -
    (actualMain A e N hN L R : ℂ) *
      canonicalWeightedPrefixError A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

/-- The original complete signed Γ/root prefix, with its original two-stage
centering, is separated into its literal ψ errors and signed finite density. -/
theorem retainedSignedPrimePrefix_eq_canonical_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) :
    retainedSignedPrimePrefix A e N hN L R t = canonicalSignedPrimeError A e N hN L R t +
      (((t : ℝ) - A.primeForm (e (.inl 0)) L : ℝ) : ℂ) * canonicalSignedMain A e N hN L R := by
  unfold retainedSignedPrimePrefix
  rw [canonical_weighted_prefix_split A e N hN, canonical_weighted_prefix_split A e N hN]
  unfold canonicalSignedPrimeError canonicalSignedMain
  ring

/-- The exact normalized-Mangoldt functional keeps the original root model,
now as an explicit finite density multiplier and the Abel sum of actual ψ errors. -/
theorem retainedFullSignedRemainder_eq_canonical_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) =
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalSignedPrimeError A e N hN L R) +
          canonicalWindowLogMass A (e (.inl 0)) L R * canonicalSignedMain A e N hN L R := by
  rw [retainedFullSignedRemainder_eq_prefix_transform A e N hN L R hLR]
  have hfun : retainedSignedPrimePrefix A e N hN L R =
      canonicalSignedPrimeError A e N hN L R + canonicalSignedMain A e N hN L R •
        (fun (t : ℕ) ↦ (((t : ℝ) - A.primeForm (e (.inl 0)) L : ℝ) : ℂ)) := by
    funext t
    rw [retainedSignedPrimePrefix_eq_canonical_center]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, map_add, map_smul]
  simp only [canonicalWindowLogMass, smul_eq_mul, mul_comm]


end
end Erdos287.ClassicalDI.NonSpectral
