import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedColumnEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeJointDictionary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

theorem finiteSupportedColumn_energy_le {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (P : ι → Prop) [DecidablePred P]
    (f : ι → κ) (C : κ → ℂ) (hmap : ∀ i ∈ S, P i → f i ∈ T)
    (hinj : Set.InjOn f (↑(S.filter P) : Set ι)) :
    (∑ i ∈ S, ‖if P i then C (f i) else 0‖ ^ 2) ≤ ∑ j ∈ T, ‖C j‖ ^ 2 := by
  calc
    _ = ∑ i ∈ S.filter P, ‖C (f i)‖ ^ 2 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    _ = ∑ j ∈ (S.filter P).image f, ‖C j‖ ^ 2 := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact hmap i (mem_filter.mp hi).1 (mem_filter.mp hi).2) (fun _ _ _ ↦ sq_nonneg _)

theorem sharedShortSignedFrequency_injective (negative : Bool) : Function.Injective (typeIFirstSignedFrequency negative) := by
  intro m n h
  cases negative <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true] at h <;> omega

def sharedShortDIPhysicalIndex {U V : ℝ} (Δ : ℕ) (negativeW : Bool)
    (p : coprimeDyadicPairs U V × ℕ) : ℕ × (ℕ × ℤ) :=
  (p.1.val.val.2, p.1.val.val.1 / Δ, typeIFirstSignedFrequency negativeW p.2)

def sharedShortDIPhysicalCoefficient {U V : ℝ} (Δ : ℕ) (negativeW : Bool)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (q : coprimeDyadicPairs U V) (w : ℕ) : ℂ :=
  if Δ ∣ q.val.val.1 ∧ sharedShortDIPhysicalIndex Δ negativeW (q, w) ∈ A ×ˢ (Js ×ˢ W) then
    sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a q.val.val.2
      (q.val.val.1 / Δ) (typeIFirstSignedFrequency negativeW w) else 0

theorem sharedShortDIPhysicalCoefficient_energy_le {U V : ℝ} (Q : ℝ) (Δ : ℕ) (negativeW : Bool)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    columnEnergy Q (sharedShortDIPhysicalCoefficient (U := U) (V := V) Δ negativeW
      A K Kt ℓ G N H J β τ z y a Js W) ≤
      ∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W, ‖sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w‖ ^ 2 := by
  let S := (univ : Finset (coprimeDyadicPairs U V)) ×ˢ frequencyWindow Q
  let T := A ×ˢ (Js ×ˢ W)
  let P (p : coprimeDyadicPairs U V × ℕ) :=
    Δ ∣ p.1.val.val.1 ∧ sharedShortDIPhysicalIndex Δ negativeW p ∈ T
  let C (p : ℕ × (ℕ × ℤ)) := sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a p.1 p.2.1 p.2.2
  have hinj : Set.InjOn (sharedShortDIPhysicalIndex (U := U) (V := V) Δ negativeW)
      (↑(S.filter P) : Set (coprimeDyadicPairs U V × ℕ)) := by
    intro p hp q hq he
    have hpD : Δ ∣ p.1.val.val.1 := (mem_filter.mp hp).2.1
    have hqD : Δ ∣ q.1.val.val.1 := (mem_filter.mp hq).2.1
    have hquot : p.1.val.val.1 / Δ = q.1.val.val.1 / Δ := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.1) he
    have hv : p.1.val.val.2 = q.1.val.val.2 := congrArg Prod.fst he
    have hw : p.2 = q.2 := sharedShortSignedFrequency_injective negativeW
      (congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.2) he)
    apply Prod.ext _ hw
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext _ hv
    calc
      _ = Δ * (p.1.val.val.1 / Δ) := (Nat.mul_div_cancel' hpD).symm
      _ = Δ * (q.1.val.val.1 / Δ) := by rw [hquot]
      _ = _ := Nat.mul_div_cancel' hqD
  have hh := finiteSupportedColumn_energy_le S T P (sharedShortDIPhysicalIndex Δ negativeW) C
    (fun p hp hP ↦ hP.2) hinj
  simpa only [columnEnergy, sharedShortDIPhysicalCoefficient, S, T, P, C, sharedShortDIPhysicalIndex,
    sum_product] using hh

end

end Erdos287.PairPrimeMoment
