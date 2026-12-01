import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyPhysical
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalGridExtend
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Assembly.Windows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sharedShortDIMappedPhysicalB sharedShortDIJoinedColumn typeISecondNativeKernel

theorem sharedShortMappedNativeUs_subset_initial (scale : ℕ) (Js : Finset ℕ) (L : ℕ)
    (hL : ∀ j ∈ Js, scale * j ≤ L) : sharedShortMappedNativeUs scale Js ⊆ typeISecondInitialPNats L := by
  intro u hu
  apply (typeISecondInitialPNats_mem L u).mpr
  obtain ⟨j, hj, he⟩ := mem_image.mp (mem_filter.mp (mem_subtype.mp hu)).1
  have he' : scale * j = (u : ℕ) := he
  exact he' ▸ hL j hj

theorem sharedShortMappedNativeVs_subset_initial (dL a₂ : ℕ) (A : Finset ℕ) (L : ℕ)
    (hL : ∀ q ∈ A, (q / a₂) * dL ≤ L) :
    sharedShortMappedNativeVs dL a₂ A ⊆ typeISecondInitialPNats L := by
  intro v hv
  apply (typeISecondInitialPNats_mem L v).mpr
  obtain ⟨q, hq, he⟩ := mem_image.mp (mem_filter.mp (mem_subtype.mp hv)).1
  have he' : (q / a₂) * dL = (v : ℕ) := he
  exact he' ▸ hL q hq

theorem sharedShortDIMappedPhysicalBlock_initial_completion (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (scale dL a₂ : ℕ) (ha₂ : 0 < a₂) (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (Ns Hs : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W W' : Finset ℤ) (Cs : Finset ℕ+) (Lu Lv : ℕ)
    (hLu : ∀ j ∈ Js, scale * j ≤ Lu) (hLv : ∀ q ∈ A, (q / a₂) * dL ≤ Lv) (hW : W ⊆ W') :
    sharedShortPhysicalBlock ψ g D C (sharedShortMappedNativeUs scale Js) (sharedShortMappedNativeVs dL a₂ A) W Cs
      (fun u v w ↦ sharedShortDIMappedPhysicalB scale dL a₂ A K Kt ℓ G Ns Hs J β τ x y a Js W u v w) =
    sharedShortPhysicalBlock ψ g D C (typeISecondInitialPNats Lu) (typeISecondInitialPNats Lv) W' Cs
      (fun u v w ↦ sharedShortDIMappedPhysicalB scale dL a₂ A K Kt ℓ G Ns Hs J β τ x y a Js W u v w) := by
  apply sharedShortPhysicalBlock_extend ψ g D C _ _ _ _ W W' Cs _
    (sharedShortMappedNativeUs_subset_initial scale Js Lu hLu) (sharedShortMappedNativeVs_subset_initial dL a₂ A Lv hLv) hW
  intro u hu v hv w hw hne
  obtain ⟨hU, hV, hWmem⟩ := sharedShortDIMappedPhysicalB_nonzero_grid scale dL a₂ ha₂
    A K Kt ℓ G Ns Hs J β τ x y a Js W u v w hne
  exact ⟨mem_subtype.mpr (mem_filter.mpr ⟨hU, u.pos⟩), mem_subtype.mpr (mem_filter.mpr ⟨hV, v.pos⟩), hWmem⟩

end
end Erdos287.PairPrimeMoment
