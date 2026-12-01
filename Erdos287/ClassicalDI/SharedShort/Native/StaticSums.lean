import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SubtypeSum

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus

set_option maxHeartbeats 60000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem sum_actualDensityRoot_static (short : ℕ) (F : Dispersion.ActualDensityRoot A e N S T short → ℂ) :
    (∑ i, F i) = ∑ i : Dispersion.ActualDensityRoot A e N S T 1,
      if hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 then
        F (actualSharedDynamicRoot i hi) else 0 := by
  calc
    _ = ∑ i : {i : Dispersion.ActualDensityRoot A e N S T 1 // Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2},
        F (actualSharedDynamicRoot i.val i.property) := by
      apply Fintype.sum_equiv (actualSharedRootEquiv short)
      intro i
      cases i
      rfl
    _ = _ := finiteSubtype_sum_dite _ _

theorem sum_actualDensityRoot_pair_static (short : ℕ)
    (F : Dispersion.ActualDensityRoot A e N S T short → Dispersion.ActualDensityRoot A e N S T short → ℂ) :
    (∑ i, ∑ z, F i z) = ∑ i : Dispersion.ActualDensityRoot A e N S T 1, ∑ z : Dispersion.ActualDensityRoot A e N S T 1,
      if hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 then
        if hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2 then
          F (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) else 0
      else 0 := by
  rw [sum_actualDensityRoot_static short]
  apply sum_congr rfl
  intro i hi
  by_cases hg : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2
  · simp only [dif_pos hg]
    exact sum_actualDensityRoot_static short _
  · simp only [dif_neg hg, sum_const_zero]

theorem sum_short_actualDensityRoot_pair_static (C : Finset ℕ)
    (F : (short : ℕ) → Dispersion.ActualDensityRoot A e N S T short → Dispersion.ActualDensityRoot A e N S T short → ℂ) :
    (∑ short ∈ C, ∑ i, ∑ z, F short i z) =
    ∑ i : Dispersion.ActualDensityRoot A e N S T 1, ∑ z : Dispersion.ActualDensityRoot A e N S T 1, ∑ short ∈ C,
      if hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 then
        if hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2 then
          F short (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) else 0
      else 0 := by
  calc
    _ = ∑ short ∈ C, ∑ i : Dispersion.ActualDensityRoot A e N S T 1, ∑ z : Dispersion.ActualDensityRoot A e N S T 1,
        if hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 then
          if hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2 then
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

end Erdos287.ClassicalDI.SharedShort.Native
