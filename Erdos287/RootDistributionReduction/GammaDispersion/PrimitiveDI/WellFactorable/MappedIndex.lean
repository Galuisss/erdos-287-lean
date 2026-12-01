import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedCoefficient

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

attribute [local irreducible] sharedShortDIJoinedColumn

def sharedShortMappedIndex (scale leftDiv rightMul : ℕ) (p : ℕ × (ℕ × ℤ)) : ℕ × (ℕ × ℤ) :=
  ((p.2.1 / leftDiv) * rightMul, p.1 / scale, p.2.2)

theorem sharedShortMappedIndex_injective (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul)
    {p q : ℕ × (ℕ × ℤ)} (hpS : scale ∣ p.1) (hpD : leftDiv ∣ p.2.1)
    (hqS : scale ∣ q.1) (hqD : leftDiv ∣ q.2.1)
    (he : sharedShortMappedIndex scale leftDiv rightMul p = sharedShortMappedIndex scale leftDiv rightMul q) : p = q := by
  have huq : p.1 / scale = q.1 / scale := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.1) he
  have hvq : p.2.1 / leftDiv = q.2.1 / leftDiv := Nat.eq_of_mul_eq_mul_right hMul (congrArg Prod.fst he)
  have hw := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.2) he
  change p.2.2 = q.2.2 at hw
  apply Prod.ext
  · calc
      p.1 = scale * (p.1 / scale) := (Nat.mul_div_cancel' hpS).symm
      _ = scale * (q.1 / scale) := by rw [huq]
      _ = q.1 := Nat.mul_div_cancel' hqS
  · apply Prod.ext _ hw
    calc
      p.2.1 = leftDiv * (p.2.1 / leftDiv) := (Nat.mul_div_cancel' hpD).symm
      _ = leftDiv * (q.2.1 / leftDiv) := by rw [hvq]
      _ = q.2.1 := Nat.mul_div_cancel' hqD

def sharedShortDIMappedPhysicalB (scale leftDiv rightMul : ℕ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (u v : ℕ) (w : ℤ) : ℂ :=
  if scale ∣ u ∧ leftDiv ∣ v ∧ sharedShortMappedIndex scale leftDiv rightMul (u, v, w) ∈ A ×ˢ (Js ×ˢ W) then
    sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a ((v / leftDiv) * rightMul) (u / scale) w else 0

def sharedShortDIMappedPhysicalCoefficient {U V : ℝ} (scale leftDiv rightMul : ℕ) (negativeW : Bool)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (q : coprimeDyadicPairs U V) (w : ℕ) : ℂ :=
  sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G N H J β τ z y a Js W
    q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW w)

theorem sharedShortDIMappedPhysicalCoefficient_energy_le {U V : ℝ} (Q : ℝ)
    (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul) (negativeW : Bool)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    columnEnergy Q (sharedShortDIMappedPhysicalCoefficient (U := U) (V := V) scale leftDiv rightMul negativeW
      A K Kt ℓ G N H J β τ z y a Js W) ≤
      ∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W, ‖sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w‖ ^ 2 := by
  let S := (univ : Finset (coprimeDyadicPairs U V)) ×ˢ frequencyWindow Q
  let T := A ×ˢ (Js ×ˢ W)
  let f (p : coprimeDyadicPairs U V × ℕ) := sharedShortMappedIndex scale leftDiv rightMul
    (p.1.val.val.1, p.1.val.val.2, typeIFirstSignedFrequency negativeW p.2)
  let P (p : coprimeDyadicPairs U V × ℕ) := scale ∣ p.1.val.val.1 ∧ leftDiv ∣ p.1.val.val.2 ∧ f p ∈ T
  let C (p : ℕ × (ℕ × ℤ)) := sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a p.1 p.2.1 p.2.2
  have hinj : Set.InjOn f (↑(S.filter P) : Set (coprimeDyadicPairs U V × ℕ)) := by
    intro p hp q hq he
    have hps := (mem_filter.mp hp).2
    have hqs := (mem_filter.mp hq).2
    have hnat := sharedShortMappedIndex_injective scale leftDiv rightMul hMul hps.1 hps.2.1 hqs.1 hqs.2.1 he
    have hu := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.1) hnat
    have hv : p.1.val.val.2 = q.1.val.val.2 := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.1) hnat
    have hw : p.2 = q.2 := sharedShortSignedFrequency_injective negativeW
      (congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.2) hnat)
    apply Prod.ext _ hw
    exact Subtype.ext (Subtype.ext (Prod.ext hu hv))
  have hh := finiteSupportedColumn_energy_le S T P f C (fun p hp hP ↦ hP.2.2) hinj
  simpa only [columnEnergy, sharedShortDIMappedPhysicalCoefficient, sharedShortDIMappedPhysicalB,
    sharedShortMappedIndex, S, T, P, f, C, sum_product] using hh

end
end Erdos287.PairPrimeMoment
