import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses
namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical
attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelClass_data
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hcl : cl ∈ actualSharedLabelClasses P) :
    0 < cl.overlap ∧ 0 < cl.auxLeft ∧ 0 < cl.auxRight ∧ 0 < cl.mainLeft ∧ 0 < cl.mainRight ∧
      cl.auxLeft ∣ cl.overlap ∧ cl.auxRight ∣ cl.overlap := by
  obtain ⟨p, hp, he⟩ := mem_image.mp hcl
  have hm := (mem_sharedShortLabelClassCarrier (actualSharedLabelOverlap p.1 p.2) _).mp
    (actualSharedLabelClass_mem_carrier p.1 p.2 _ le_rfl)
  rw [he] at hm
  refine ⟨(mem_Icc.mp hm.1).1, (mem_Icc.mp hm.2.1).1, (mem_Icc.mp hm.2.2.1).1,
    (mem_Icc.mp hm.2.2.2.1).1, (mem_Icc.mp hm.2.2.2.2).1, ?_, ?_⟩
  · rw [← he]
    exact Nat.gcd_dvd_left _ _
  · rw [← he]
    exact Nat.gcd_dvd_left _ _

end
end Erdos287.PairPrimeMoment
