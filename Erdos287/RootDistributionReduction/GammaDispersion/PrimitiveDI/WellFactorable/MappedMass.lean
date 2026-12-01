import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedIndex
import Erdos287.DITail.Coefficients

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortDIJoinedColumn

theorem sharedShortDIMappedPhysicalB_coefficientMass_le (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) :
    DITail.coefficientMass Us Vs Ws
      (fun u v w ↦ sharedShortDIMappedPhysicalB scale leftDiv rightMul
        A K Kt ℓ G N H J β τ z y a Js W u v w) ≤
      ∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W, ‖sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w‖ ^ 2 := by
  let S := Us ×ˢ (Vs ×ˢ Ws)
  let T := A ×ˢ (Js ×ˢ W)
  let f (p : ℕ+ × (ℕ+ × ℤ)) := sharedShortMappedIndex scale leftDiv rightMul ((p.1 : ℕ), (p.2.1 : ℕ), p.2.2)
  let P (p : ℕ+ × (ℕ+ × ℤ)) := scale ∣ (p.1 : ℕ) ∧ leftDiv ∣ (p.2.1 : ℕ) ∧ f p ∈ T
  let C (p : ℕ × (ℕ × ℤ)) := sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a p.1 p.2.1 p.2.2
  have hinj : Set.InjOn f (↑(S.filter P) : Set (ℕ+ × (ℕ+ × ℤ))) := by
    intro p hp q hq he
    have hps := (mem_filter.mp hp).2
    have hqs := (mem_filter.mp hq).2
    have hnat := sharedShortMappedIndex_injective scale leftDiv rightMul hMul hps.1 hps.2.1 hqs.1 hqs.2.1 he
    have hu := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.1) hnat
    have hv := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.1) hnat
    have hw := congrArg (fun x : ℕ × (ℕ × ℤ) ↦ x.2.2) hnat
    exact Prod.ext (PNat.coe_injective hu) (Prod.ext (PNat.coe_injective hv) hw)
  have hh := finiteSupportedColumn_energy_le S T P f C (fun p hp hP ↦ hP.2.2) hinj
  simpa only [DITail.coefficientMass, sharedShortDIMappedPhysicalB, sharedShortMappedIndex,
    S, T, P, f, C, sum_product] using hh

end
end Erdos287.PairPrimeMoment
