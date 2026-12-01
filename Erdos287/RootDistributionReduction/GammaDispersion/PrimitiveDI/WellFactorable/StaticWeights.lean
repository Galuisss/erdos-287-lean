import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticRoots
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem squarefree_coprimeWFFactor (f : ArithmeticFunction ℂ) (s r : ℕ) :
    squarefreeArithmeticFactor (coprimeWFFactor f s) r =
      if r.Coprime s then squarefreeArithmeticFactor f r else 0 := by
  change (if Squarefree r then (if r.Coprime s then f r else 0) else 0) =
    if r.Coprime s then (if Squarefree r then f r else 0) else 0
  by_cases hr : Squarefree r <;> by_cases hs : r.Coprime s <;>
    simp only [hr, hs, ite_true, ite_false, ite_self]

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem actualDensityWeight_coprimeWF (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s : ℕ) (i : ActualDensityRoot A e N S T 1) :
    actualDensityWeight hN (coprimeWFFactor f s) i =
      if i.1.val.2.Coprime s then actualDensityWeight hN f i else 0 := by
  simp only [actualDensityWeight, retainedRootWFWeight, squarefree_coprimeWFFactor,
    mul_ite, mul_zero]

theorem actualSharedStaticPairWeight_coprimeWF (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (i : ActualDensityRoot A e N S T 1) :
    actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i =
      if (i.1.val.2 * s, i.1.val.1) ∈ P ∧ i.1.val.2.Coprime s then actualDensityWeight hN f i else 0 := by
  unfold actualSharedStaticPairWeight
  rw [actualDensityWeight_coprimeWF]
  by_cases hp : (i.1.val.2 * s, i.1.val.1) ∈ P <;> by_cases hc : i.1.val.2.Coprime s <;>
    simp only [hp, hc, ite_true, ite_false, true_and, false_and, and_true, and_false]

end

end Erdos287.PairPrimeMoment
