import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedIndex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortDIJoinedColumn

def sharedShortMappedOriginalIndex (scale leftDiv rightMul : ℕ) (p : ℕ × (ℕ × ℤ)) : ℕ × (ℕ × ℤ) :=
  (scale * p.2.1, (p.1 / rightMul) * leftDiv, p.2.2)

theorem sharedShortMappedIndex_original (scale leftDiv rightMul : ℕ)
    (hscale : 0 < scale) (hleft : 0 < leftDiv) (p : ℕ × (ℕ × ℤ)) (hp : rightMul ∣ p.1) :
    sharedShortMappedIndex scale leftDiv rightMul (sharedShortMappedOriginalIndex scale leftDiv rightMul p) = p := by
  rcases p with ⟨v, j, w⟩
  simp only [sharedShortMappedIndex, sharedShortMappedOriginalIndex,
    Nat.mul_div_cancel _ hleft, Nat.mul_div_cancel_left _ hscale, Nat.div_mul_cancel hp]

theorem sharedShortMappedOriginalIndex_mapped (scale leftDiv rightMul : ℕ)
    (hMul : 0 < rightMul) (p : ℕ × (ℕ × ℤ)) (hpS : scale ∣ p.1) (hpD : leftDiv ∣ p.2.1) :
    sharedShortMappedOriginalIndex scale leftDiv rightMul (sharedShortMappedIndex scale leftDiv rightMul p) = p := by
  rcases p with ⟨u, v, w⟩
  simp only [sharedShortMappedOriginalIndex, sharedShortMappedIndex,
    Nat.mul_div_cancel _ hMul, Nat.mul_div_cancel' hpS, Nat.div_mul_cancel hpD]

theorem finite_mapped_index_pairing
    (S T : Finset (ℕ × (ℕ × ℤ))) (scale leftDiv rightMul : ℕ)
    (hscale : 0 < scale) (hleft : 0 < leftDiv) (hMul : 0 < rightMul)
    (C F : ℕ × (ℕ × ℤ) → ℂ) :
    (∑ p ∈ S, if scale ∣ p.1 ∧ leftDiv ∣ p.2.1 ∧ sharedShortMappedIndex scale leftDiv rightMul p ∈ T then
      C (sharedShortMappedIndex scale leftDiv rightMul p) * F p else 0) =
      ∑ q ∈ T, if rightMul ∣ q.1 ∧ sharedShortMappedOriginalIndex scale leftDiv rightMul q ∈ S then
        C q * F (sharedShortMappedOriginalIndex scale leftDiv rightMul q) else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun p hp ↦ sharedShortMappedIndex scale leftDiv rightMul p)
  · intro p hp
    have hh := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨hh.2.2, ?_, ?_⟩
    · exact dvd_mul_left rightMul (p.2.1 / leftDiv)
    · rw [sharedShortMappedOriginalIndex_mapped scale leftDiv rightMul hMul p hh.1 hh.2.1]
      exact (mem_filter.mp hp).1
  · intro p hp q hq he
    exact sharedShortMappedIndex_injective scale leftDiv rightMul hMul
      (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.1
      (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2.1 he
  · intro q hq
    have hh := (mem_filter.mp hq).2
    have he := sharedShortMappedIndex_original scale leftDiv rightMul hscale hleft q hh.1
    refine ⟨sharedShortMappedOriginalIndex scale leftDiv rightMul q,
      mem_filter.mpr ⟨hh.2, ?_⟩, he⟩
    refine ⟨dvd_mul_right scale q.2.1, dvd_mul_left leftDiv (q.1 / rightMul), ?_⟩
    rw [he]
    exact (mem_filter.mp hq).1
  · intro p hp
    rw [sharedShortMappedOriginalIndex_mapped scale leftDiv rightMul hMul p
      (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.1]

theorem sharedShortDIMappedPhysicalB_pairing
    (Us Vs : Finset ℕ) (Ws : Finset ℤ) (scale leftDiv rightMul : ℕ)
    (hscale : 0 < scale) (hleft : 0 < leftDiv) (hMul : 0 < rightMul)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (F : ℕ → ℕ → ℤ → ℂ) :
    (∑ u ∈ Us, ∑ v ∈ Vs, ∑ w ∈ Ws,
      sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G N H J β τ z y a Js W u v w * F u v w) =
      ∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W,
        if rightMul ∣ v ∧ (scale * j, (v / rightMul) * leftDiv, w) ∈ Us ×ˢ (Vs ×ˢ Ws) then
          sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w *
            F (scale * j) ((v / rightMul) * leftDiv) w
        else 0 := by
  have he := finite_mapped_index_pairing (Us ×ˢ (Vs ×ˢ Ws)) (A ×ˢ (Js ×ˢ W))
    scale leftDiv rightMul hscale hleft hMul
    (fun p : ℕ × (ℕ × ℤ) ↦ sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a p.1 p.2.1 p.2.2)
    (fun p : ℕ × (ℕ × ℤ) ↦ F p.1 p.2.1 p.2.2)
  trans ∑ u ∈ Us, ∑ v ∈ Vs, ∑ w ∈ Ws,
    if scale ∣ u ∧ leftDiv ∣ v ∧ sharedShortMappedIndex scale leftDiv rightMul (u, v, w) ∈ A ×ˢ (Js ×ˢ W) then
      sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a ((v / leftDiv) * rightMul) (u / scale) w * F u v w else 0
  · apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro w hw
    unfold sharedShortDIMappedPhysicalB
    split_ifs <;> simp only [zero_mul]
  · simp only [sum_product, sharedShortMappedOriginalIndex, sharedShortMappedIndex] at he
    simp only [sharedShortMappedIndex]
    refine Eq.trans ?_ (he.trans ?_)
    · apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro w hw
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    · apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro w hw
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

end
end Erdos287.PairPrimeMoment
