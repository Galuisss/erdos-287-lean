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
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

theorem sharedShort_divisor_quotient_inj (b r s : ℕ) (hr : b ∣ r) (hs : b ∣ s)
    (he : r / b = s / b) : r = s := by
  calc
    r = b * (r / b) := (Nat.mul_div_cancel' hr).symm
    _ = b * (s / b) := by rw [he]
    _ = s := Nat.mul_div_cancel' hs

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedDividedLabelPair (b₁ b₂ : ℕ)
    (p : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) :
    (ℕ × ℕ) × (ℕ × ℕ) := ((p.1.val.1, p.2.val.1), (p.1.val.2 / b₁, p.2.val.2 / b₂))

theorem actualSharedDividedLabelPair_injOn
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)) (b₁ b₂ : ℕ)
    (h₁ : ∀ p ∈ P, b₁ ∣ p.1.val.2) (h₂ : ∀ p ∈ P, b₂ ∣ p.2.val.2) :
    Set.InjOn (actualSharedDividedLabelPair (A := A) (e := e) (N := N) (Aux := Aux) (WF := WF) b₁ b₂)
      (↑P : Set (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)) := by
  intro p hp q hq he
  have hq₁ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1) he
  have hq₂ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2) he
  have hr₁ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1) he
  have hr₂ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2) he
  exact Prod.ext
    (Subtype.ext (Prod.ext hq₁ (sharedShort_divisor_quotient_inj b₁ _ _ (h₁ p hp) (h₁ q hq) hr₁)))
    (Subtype.ext (Prod.ext hq₂ (sharedShort_divisor_quotient_inj b₂ _ _ (h₂ p hp) (h₂ q hq) hr₂)))

theorem actualSharedDividedLabelPair_sum_le
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (b₁ b₂ : ℕ) (A₁ A₂ R₁ R₂ : Finset ℕ)
    (h₁ : ∀ p ∈ P, b₁ ∣ p.1.val.2) (h₂ : ∀ p ∈ P, b₂ ∣ p.2.val.2)
    (hmap : ∀ p ∈ P, actualSharedDividedLabelPair b₁ b₂ p ∈ (A₁ ×ˢ A₂) ×ˢ (R₁ ×ˢ R₂))
    (F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ)
    (hF : ∀ x ∈ (A₁ ×ˢ A₂) ×ˢ (R₁ ×ˢ R₂), 0 ≤ F x) :
    (∑ p ∈ P, F (actualSharedDividedLabelPair b₁ b₂ p)) ≤
      ∑ q₁ ∈ A₁, ∑ q₂ ∈ A₂, ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, F ((q₁, q₂), (r₁, r₂)) := by
  let f := actualSharedDividedLabelPair (A := A) (e := e) (N := N) (Aux := Aux) (WF := WF) b₁ b₂
  have hinj := actualSharedDividedLabelPair_injOn P b₁ b₂ h₁ h₂
  calc
    _ = ∑ x ∈ P.image f, F x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ (A₁ ×ˢ A₂) ×ˢ (R₁ ×ˢ R₂), F x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        exact hmap p hp
      · intro x hx hxp
        exact hF x hx
    _ = _ := by simp only [sum_product]

end
end Erdos287.ClassicalDI.SharedShort.Native
