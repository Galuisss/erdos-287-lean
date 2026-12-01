import Erdos287.ClassicalDI.Dispersion.Canonical
import Erdos287.ClassicalDI.SieveModel.FusedSupport
import Erdos287.ClassicalDI.SieveModel.CoefficientBounds
import Erdos287.RootDistributionReduction.RetainedHB

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def gammaLargeCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then actualRhoTwoStageCoefficient A e N hN L R q else 0,
    by simp⟩

def canonicalGammaLargeUnitPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) : ℂ :=
  ∑ q ∈ SieveModel.fusedSieveCarrier N, gammaLargeCoefficient A e N hN L R q *
    canonicalRetainedUnitPrefixError A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q (A.primeForm (e (.inl 0)) L) t

def LargeGammaBudget : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N),
    ∀ (i j : Fin sieveDimension) (hij : i ≠ j),
      ‖finiteAbelTransform (A.primeForm i (Template145.sieveWindowLower N))
        (A.primeForm i (Template145.sieveWindowUpper N))
        (canonicalGammaLargeUnitPrimeError A (SieveModelIntegral.twoMarkedEquiv i j hij) N hN
          (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N))‖ ≤
        (5 / 1000000 : ℝ) * pairReference A N

end
end Erdos287.ClassicalDI.Dispersion
