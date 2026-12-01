import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.Rows
import Erdos287.RootDistributionReduction.AllUnitTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualAuxUnitDensity {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier S T,
    actualUnitRootPairDensity A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

def actualAuxUnitBZero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier S T,
    actualUnitRootPairBZero A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

def actualAuxUnitFrequencySum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier S T,
    actualUnitRootPairFrequencySum A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

def actualAuxUnitRegularSum {n : ℕ} (negative : Bool) (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier S T,
    actualUnitRootPairRegularSum negative A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

/-- The exact full finite centered arithmetic functional, with every root
and divisor label, separates into the paid b=0 row and the two native signs. -/
theorem actualAuxUnitFrequencySum_sectors {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualAuxUnitFrequencySum A e N hN f S T V β short M =
      actualAuxUnitBZero A e N hN f S T V β short M +
        actualAuxUnitRegularSum true A e N hN f S T V β short M +
          actualAuxUnitRegularSum false A e N hN f S T V β short M := by
  simp only [actualAuxUnitFrequencySum, actualAuxUnitBZero, actualAuxUnitRegularSum,
    actualUnitRootPairFrequencySum_sectors, sum_add_distrib]


end

end Erdos287.PairPrimeMoment
