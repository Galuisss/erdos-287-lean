module

public import Erdos287.MaassPoincare.Unfolding
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.GroupTheory.Index
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup MeasureTheory

/-- The actual modular projection into the real projective group. -/
def modularProjective : SL(2, ℤ) →* PGL(2, ℝ) :=
  ProjGenLinGroup.mk.comp (Matrix.SpecialLinearGroup.mapGL ℝ)

lemma modularProjective_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    modularProjective g • z = g • z := by
  change ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.mapGL ℝ g) • z = g • z
  rw [UpperHalfPlane.pglMk_smul]
  rfl

lemma modularProjective_neg (g : SL(2, ℤ)) : modularProjective (-g) = modularProjective g := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  rw [modularProjective_smul, modularProjective_smul, ModularGroup.SL_neg_smul]

/-- The projective kernel is exactly the central sign, established using the true open modular cell. -/
lemma modularProjective_eq_one_iff (g : SL(2, ℤ)) :
    modularProjective g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    let z : UpperHalfPlane := ⟨⟨0, 2⟩, by norm_num⟩
    have hz : z ∈ ModularGroup.fdo := by norm_num [ModularGroup.fdo, z, Complex.normSq_apply]
    have hact : g • z = z := by rw [← modularProjective_smul, hg, one_smul]
    exact ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz (by rw [hact]; exact hz)
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [modularProjective_neg, map_one]

/-- The effective modular group as a concrete subgroup of the real projective group. -/
def effectiveModular : Subgroup PGL(2, ℝ) := modularProjective.range

/-- The surjective map to the actual effective modular group. -/
def effectiveProjection : SL(2, ℤ) →* effectiveModular := modularProjective.rangeRestrict

lemma effectiveProjection_surjective : Function.Surjective effectiveProjection :=
  MonoidHom.rangeRestrict_surjective _

@[simp] lemma effectiveProjection_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    effectiveProjection g • z = g • z := modularProjective_smul g z

/-- The effective congruence subgroup, with the exact `±I` action kernel removed. -/
def effectiveGamma0 (N : ℕ) : Subgroup effectiveModular :=
  (CongruenceSubgroup.Gamma0 N).map effectiveProjection

noncomputable def effectiveRepresentative (g : effectiveModular) : SL(2, ℤ) :=
  (effectiveProjection_surjective g).choose

lemma effectiveRepresentative_spec (g : effectiveModular) :
    effectiveProjection (effectiveRepresentative g) = g :=
  (effectiveProjection_surjective g).choose_spec

lemma effectiveRepresentative_smul (g : effectiveModular) (z : UpperHalfPlane) :
    effectiveRepresentative g • z = g • z := by
  rw [← effectiveProjection_smul, effectiveRepresentative_spec]

instance : Countable effectiveModular := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.val_injective.countable
  exact effectiveProjection_surjective.countable

instance : ContinuousConstSMul effectiveModular UpperHalfPlane where
  continuous_const_smul g := by
    have he : (fun z : UpperHalfPlane => g • z) = fun z => effectiveRepresentative g • z :=
      funext (fun z => (effectiveRepresentative_smul g z).symm)
    rw [he]
    change Continuous (fun z : UpperHalfPlane =>
      Matrix.SpecialLinearGroup.mapGL ℝ (effectiveRepresentative g) • z)
    exact continuous_const_smul _

lemma effective_measurePreserving (g : effectiveModular) :
    MeasurePreserving (g • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  have he : (fun z : UpperHalfPlane => g • z) = fun z => effectiveRepresentative g • z :=
    funext (fun z => (effectiveRepresentative_smul g z).symm)
  rw [he]
  exact modular_measurePreserving _

instance : SMulInvariantMeasure effectiveModular UpperHalfPlane volume where
  measure_preimage_smul g _ hs := (effective_measurePreserving g).measure_preimage hs.nullMeasurableSet

instance (N : ℕ) [NeZero N] : (effectiveGamma0 N).FiniteIndex :=
  Subgroup.FiniteIndex.map_of_surjective (CongruenceSubgroup.Gamma0 N) effectiveProjection_surjective

end Erdos287.MaassPoincare
