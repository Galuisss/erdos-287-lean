import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] typeISecondNativeKernel

theorem sharedShortPhysicalBlock_extend (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (Us Vs Us' Vs' : Finset ℕ+) (Ws Ws' : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) (hU : Us ⊆ Us') (hV : Vs ⊆ Vs') (hW : Ws ⊆ Ws')
    (hB : ∀ u ∈ Us', ∀ v ∈ Vs', ∀ w ∈ Ws', B u v w ≠ 0 → u ∈ Us ∧ v ∈ Vs ∧ w ∈ Ws) :
    sharedShortPhysicalBlock ψ g D C Us Vs Ws Cs B = sharedShortPhysicalBlock ψ g D C Us' Vs' Ws' Cs B := by
  let F (p : ℕ+ × (ℕ+ × ℤ)) := B p.1 p.2.1 p.2.2 *
    ∑ c ∈ Cs, g ((c : ℝ) / C) * ∑' r : ℤ,
      typeISecondNativeKernel c p.2.1 p.1 p.2.2 r * ψ ((r : ℝ) / D)
  have he := sum_subset (product_subset_product hU (product_subset_product hV hW)) (f := F) (by
    intro p hp hnot
    by_contra hne
    obtain ⟨hu, hrest⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hrest
    obtain ⟨hu', hv', hw'⟩ := hB _ hu _ hv _ hw (mul_ne_zero_iff.mp hne).1
    exact hnot (mem_product.mpr ⟨hu', mem_product.mpr ⟨hv', hw'⟩⟩))
  simpa only [F, sum_product, sharedShortPhysicalBlock] using he

end
end Erdos287.PairPrimeMoment
