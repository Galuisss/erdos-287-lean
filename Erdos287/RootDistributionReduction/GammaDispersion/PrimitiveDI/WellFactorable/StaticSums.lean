import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SubtypeSum

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus

set_option maxHeartbeats 60000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem sum_actualDensityRoot_static (short : ℕ) (F : ActualDensityRoot A e N S T short → ℂ) :
    (∑ i, F i) = ∑ i : ActualDensityRoot A e N S T 1,
      if hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2 then
        F (actualSharedDynamicRoot i hi) else 0 := by
  calc
    _ = ∑ i : {i : ActualDensityRoot A e N S T 1 // actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2},
        F (actualSharedDynamicRoot i.val i.property) := by
      apply Fintype.sum_equiv (actualSharedRootEquiv short)
      intro i
      cases i
      rfl
    _ = _ := finiteSubtype_sum_dite _ _

theorem sum_actualDensityRoot_pair_static (short : ℕ)
    (F : ActualDensityRoot A e N S T short → ActualDensityRoot A e N S T short → ℂ) :
    (∑ i, ∑ z, F i z) = ∑ i : ActualDensityRoot A e N S T 1, ∑ z : ActualDensityRoot A e N S T 1,
      if hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2 then
        if hz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2 then
          F (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) else 0
      else 0 := by
  rw [sum_actualDensityRoot_static short]
  apply sum_congr rfl
  intro i hi
  by_cases hg : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2
  · simp only [dif_pos hg]
    exact sum_actualDensityRoot_static short _
  · simp only [dif_neg hg, sum_const_zero]

theorem sum_short_actualDensityRoot_pair_static (C : Finset ℕ)
    (F : (short : ℕ) → ActualDensityRoot A e N S T short → ActualDensityRoot A e N S T short → ℂ) :
    (∑ short ∈ C, ∑ i, ∑ z, F short i z) =
    ∑ i : ActualDensityRoot A e N S T 1, ∑ z : ActualDensityRoot A e N S T 1, ∑ short ∈ C,
      if hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2 then
        if hz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2 then
          F short (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) else 0
      else 0 := by
  calc
    _ = ∑ short ∈ C, ∑ i : ActualDensityRoot A e N S T 1, ∑ z : ActualDensityRoot A e N S T 1,
        if hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2 then
          if hz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2 then
            F short (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) else 0
        else 0 := by
      apply sum_congr rfl
      intro short hs
      exact sum_actualDensityRoot_pair_static short (F short)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]

end

end Erdos287.PairPrimeMoment
