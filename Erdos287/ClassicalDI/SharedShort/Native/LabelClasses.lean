import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualLcmEnergy
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedNativeDictionary
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelArithmeticInequalities

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelClass (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) : SharedShortLabelClass :=
  let g := actualSharedLabelOverlap l z
  ⟨g, Nat.gcd g l.val.1, Nat.gcd g z.val.1, Nat.gcd g l.val.2, Nat.gcd g z.val.2⟩

def actualSharedLabelClasses (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)) :
    Finset SharedShortLabelClass := P.image (fun p ↦ actualSharedLabelClass p.1 p.2)

theorem actualSharedLabelClass_mem_carrier (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (B : ℕ)
    (hB : actualSharedLabelOverlap l z ≤ B) : actualSharedLabelClass l z ∈ sharedShortLabelClassCarrier B := by
  have hg := actualSharedLabelOverlap_pos l z
  have hbound (v : ℕ) (hv : 0 < v) : Nat.gcd (actualSharedLabelOverlap l z) v ∈ Icc 1 B :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hv, (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ v)).trans hB⟩
  exact (mem_sharedShortLabelClassCarrier B _).mpr
    ⟨mem_Icc.mpr ⟨hg, hB⟩, hbound _ (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero),
      hbound _ (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good z).1.ne_zero),
      hbound _ (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1),
      hbound _ (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z).2.2.2.1)⟩

theorem actualSharedLabelClasses_card_le
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)) (B : ℕ)
    (hB : ∀ p ∈ P, actualSharedLabelOverlap p.1 p.2 ≤ B) : (actualSharedLabelClasses P).card ≤ B ^ 5 := by
  apply (card_le_card ?_).trans (sharedShortLabelClassCarrier_card B)
  intro c hc
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
  exact actualSharedLabelClass_mem_carrier p.1 p.2 B (hB p hp)

theorem actualSharedLabelClasses_sum {E : Type*} [AddCommMonoid E]
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (F : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1 → E) :
    (∑ p ∈ P, F p) = ∑ c ∈ actualSharedLabelClasses P,
      ∑ p ∈ P.filter (fun p ↦ actualSharedLabelClass p.1 p.2 = c), F p :=
  (sum_fiberwise_of_maps_to (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩) F).symm

end
end Erdos287.ClassicalDI.SharedShort.Native
