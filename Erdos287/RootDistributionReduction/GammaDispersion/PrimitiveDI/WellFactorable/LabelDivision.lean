import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_divisor_quotient_inj (b r s : ℕ) (hr : b ∣ r) (hs : b ∣ s)
    (he : r / b = s / b) : r = s := by
  calc
    r = b * (r / b) := (Nat.mul_div_cancel' hr).symm
    _ = b * (s / b) := by rw [he]
    _ = s := Nat.mul_div_cancel' hs

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedDividedLabelPair (b₁ b₂ : ℕ)
    (p : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) :
    (ℕ × ℕ) × (ℕ × ℕ) := ((p.1.val.1, p.2.val.1), (p.1.val.2 / b₁, p.2.val.2 / b₂))

theorem actualSharedDividedLabelPair_injOn
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1)) (b₁ b₂ : ℕ)
    (h₁ : ∀ p ∈ P, b₁ ∣ p.1.val.2) (h₂ : ∀ p ∈ P, b₂ ∣ p.2.val.2) :
    Set.InjOn (actualSharedDividedLabelPair (A := A) (e := e) (N := N) (Aux := Aux) (WF := WF) b₁ b₂)
      (↑P : Set (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1)) := by
  intro p hp q hq he
  have hq₁ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1) he
  have hq₂ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2) he
  have hr₁ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1) he
  have hr₂ := congrArg (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2) he
  exact Prod.ext
    (Subtype.ext (Prod.ext hq₁ (sharedShort_divisor_quotient_inj b₁ _ _ (h₁ p hp) (h₁ q hq) hr₁)))
    (Subtype.ext (Prod.ext hq₂ (sharedShort_divisor_quotient_inj b₂ _ _ (h₂ p hp) (h₂ q hq) hr₂)))

theorem actualSharedDividedLabelPair_sum_le
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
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
end Erdos287.PairPrimeMoment
