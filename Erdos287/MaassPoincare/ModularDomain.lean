module

public import Erdos287.MaassPoincare.ModularBoundary
public import Mathlib.MeasureTheory.Group.FundamentalDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

lemma effective_fdo_unique (g : effectiveModular) (z : UpperHalfPlane)
    (hz : z ∈ ModularGroup.fdo) (hg : g • z ∈ ModularGroup.fdo) : g = 1 := by
  have hh : effectiveRepresentative g • z ∈ ModularGroup.fdo := by
    rw [effectiveRepresentative_smul]
    exact hg
  have hsign := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hh
  have hp := (modularProjective_eq_one_iff (effectiveRepresentative g)).2 hsign
  have he : effectiveProjection (effectiveRepresentative g) = 1 := Subtype.ext hp
  rwa [effectiveRepresentative_spec] at he

lemma effective_fdo_disjoint (g : effectiveModular) (hg : g ≠ 1) :
    Disjoint (g • ModularGroup.fdo) ModularGroup.fdo := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨w, hw, rfl⟩ := hz
  exact hg (effective_fdo_unique g w hw hz')

/-- The true open modular cell is a hyperbolic-area fundamental domain for the effective modular
matrix group; its central sign kernel has been removed explicitly. -/
lemma isFundamentalDomain_effectiveModular :
    IsFundamentalDomain effectiveModular ModularGroup.fdo volume :=
  IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    effectiveModular_ae_covers (fun g hg => (effective_fdo_disjoint g hg).aedisjoint)
    (fun g => (effective_measurePreserving g).quasiMeasurePreserving)

end Erdos287.MaassPoincare
