import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedPairing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortDIJoinedColumn

theorem sharedShortDIMappedPhysicalB_nonzero_data (scale leftDiv rightMul : ℕ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G Ns Hs J β τ x y a Js W u v w ≠ 0) :
    scale ∣ u ∧ leftDiv ∣ v ∧ (v / leftDiv) * rightMul ∈ A ∧ u / scale ∈ Js ∧ w ∈ W := by
  have hg : scale ∣ u ∧ leftDiv ∣ v ∧ sharedShortMappedIndex scale leftDiv rightMul (u, v, w) ∈ A ×ˢ (Js ×ˢ W) := by
    by_contra hg
    apply hne
    unfold sharedShortDIMappedPhysicalB
    exact ite_eq_right hg
  have hp := mem_product.mp hg.2.2
  exact ⟨hg.1, hg.2.1, hp.1, (mem_product.mp hp.2).1, (mem_product.mp hp.2).2⟩

theorem sharedShortDIMappedPhysicalB_nonzero_grid (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G Ns Hs J β τ x y a Js W u v w ≠ 0) :
    u ∈ Js.image (fun j ↦ scale * j) ∧ v ∈ A.image (fun q ↦ (q / rightMul) * leftDiv) ∧ w ∈ W := by
  obtain ⟨hS, hD, hA, hJs, hW⟩ := sharedShortDIMappedPhysicalB_nonzero_data scale leftDiv rightMul
    A K Kt ℓ G Ns Hs J β τ x y a Js W u v w hne
  have he := sharedShortMappedOriginalIndex_mapped scale leftDiv rightMul hMul (u, v, w) hS hD
  have hu := congrArg (fun p : ℕ × (ℕ × ℤ) ↦ p.1) he
  have hv := congrArg (fun p : ℕ × (ℕ × ℤ) ↦ p.2.1) he
  exact ⟨mem_image.mpr ⟨u / scale, hJs, hu⟩,
    mem_image.mpr ⟨(v / leftDiv) * rightMul, hA, hv⟩, hW⟩

theorem sharedShortDIMappedPhysicalB_nonzero_pos (scale leftDiv rightMul : ℕ)
    (hscale : 0 < scale) (hleft : 0 < leftDiv)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (hA : ∀ q ∈ A, 0 < q) (hJs : ∀ j ∈ Js, 0 < j) (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G Ns Hs J β τ x y a Js W u v w ≠ 0) :
    0 < u ∧ 0 < v := by
  obtain ⟨hS, hD, hq, hj, hw⟩ := sharedShortDIMappedPhysicalB_nonzero_data scale leftDiv rightMul
    A K Kt ℓ G Ns Hs J β τ x y a Js W u v w hne
  have hu : 0 < scale * (u / scale) := Nat.mul_pos hscale (hJs _ hj)
  have hv : 0 < leftDiv * (v / leftDiv) := Nat.mul_pos hleft (Nat.pos_of_mul_pos_right (hA _ hq))
  rw [Nat.mul_div_cancel' hS] at hu
  rw [Nat.mul_div_cancel' hD] at hv
  exact ⟨hu, hv⟩

end
end Erdos287.PairPrimeMoment
