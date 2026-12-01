import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPhysical
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedPairing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedPairing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortAuxClassCoefficient_norm_le (cl : SharedShortLabelClass) (G : ℝ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (q₁ q₂ t n : ℕ) :
    ‖sharedShortAuxClassCoefficient cl G β q₁ q₂ t n‖ ≤ ‖β q₁ q₂ t n‖ := by
  unfold sharedShortAuxClassCoefficient
  split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl]

theorem sharedShortAuxClassCoefficient_zero_of_not_right_dvd (cl : SharedShortLabelClass) (G : ℝ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (q₁ q₂ t : ℕ) (hdiv : ¬cl.auxRight ∣ q₂) :
    sharedShortAuxClassCoefficient cl G β q₁ q₂ t = fun _ ↦ 0 := by
  have htag : ¬sharedShortAuxClassTag cl G q₁ q₂ := by
    intro h
    exact hdiv (h.2.1 ▸ Nat.gcd_dvd_right cl.overlap q₂)
  funext n
  exact ite_eq_right htag

theorem sharedShortAuxClassColumn_guard (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (q₁ q₂ t : ℕ) (τ x y : ℝ) (scale : ℤ) (k : ℕ) (w : ℤ) :
    sharedShortProductColumn Ns Hs base J (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale k w =
      if (Nat.gcd q₁ q₂ : ℝ) ≤ G then
        sharedShortProductColumn Ns Hs base J (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale k w else 0 := by
  by_cases hg : (Nat.gcd q₁ q₂ : ℝ) ≤ G
  · exact (ite_eq_left hg).symm
  · have htag : ¬sharedShortAuxClassTag cl G q₁ q₂ := fun h ↦ hg h.2.2
    rw [ite_eq_right hg]
    unfold sharedShortAuxClassCoefficient
    rw [sharedShortProductColumn_tag, ite_eq_right htag]

theorem sharedShortAuxClassJoinedColumn_zero_of_not_right_dvd
    (cl : SharedShortLabelClass) (G : ℝ) (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (v j : ℕ) (w : ℤ) (hdiv : ¬cl.auxRight ∣ v) :
    sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J (sharedShortAuxClassCoefficient cl G β) τ x y a v j w = 0 := by
  unfold sharedShortDIJoinedColumn sharedShortProductDifferenceColumn
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro t ht
  dsimp only
  rw [sharedShortAuxClassCoefficient_zero_of_not_right_dvd cl G β p.1 v t hdiv,
    sharedShortProductColumn_zero]
  split_ifs <;> rfl

theorem sharedShortAuxClass_product_joined
    (cl : SharedShortLabelClass) (G : ℝ) (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (q₂ : ℕ) (w : ℤ)
    (Js : Finset ℕ) (hJs : ∀ q ∈ A, ∀ k ∈ K, q * k ∈ Js) (F : ℕ → ℂ) :
    (∑ q₁ ∈ A, ∑ k ∈ K, ∑ t ∈ Icc 1 Kt,
      sharedShortProductColumn Ns Hs (t * ℓ * J q₁ q₂) (J q₁ q₂)
        (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y (a * t) k w * F (q₁ * k)) =
      ∑ j ∈ Js, sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J
        (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ j w * F j := by
  apply Eq.trans _ (sharedShortDIJoinedColumn_pairing A K Kt ℓ G Ns Hs J
    (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ w Js hJs F)
  apply sum_congr rfl
  intro q₁ hq₁
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro t ht
  exact congrArg (fun z : ℂ ↦ z * F (q₁ * k))
    (sharedShortAuxClassColumn_guard cl G Ns Hs _ _ β q₁ q₂ t τ x y (a * t) k w)

theorem sharedShortAuxClass_mapped_pairing
    (cl : SharedShortLabelClass) (G : ℝ) (scale dL : ℕ)
    (hscale : 0 < scale) (hdL : 0 < dL) (ha₂ : 0 < cl.auxRight)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W : Finset ℤ) (F : ℕ → ℕ → ℤ → ℂ) :
    (∑ u ∈ Js.image (fun j ↦ scale * j),
      ∑ v ∈ A.image (fun q₂ ↦ (q₂ / cl.auxRight) * dL), ∑ w ∈ W,
        sharedShortDIMappedPhysicalB scale dL cl.auxRight A K Kt ℓ G Ns Hs J
          (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w * F u v w) =
      ∑ q₂ ∈ A, ∑ j ∈ Js, ∑ w ∈ W,
        sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ j w *
          F (scale * j) ((q₂ / cl.auxRight) * dL) w := by
  rw [sharedShortDIMappedPhysicalB_pairing _ _ _ scale dL cl.auxRight hscale hdL ha₂]
  apply sum_congr rfl
  intro q₂ hq₂
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro w hw
  by_cases hdiv : cl.auxRight ∣ q₂
  · have hmem : (scale * j, (q₂ / cl.auxRight) * dL, w) ∈
        Js.image (fun j ↦ scale * j) ×ˢ (A.image (fun q₂ ↦ (q₂ / cl.auxRight) * dL) ×ˢ W) :=
      mem_product.mpr ⟨mem_image.mpr ⟨j, hj, rfl⟩, mem_product.mpr ⟨mem_image.mpr ⟨q₂, hq₂, rfl⟩, hw⟩⟩
    exact ite_eq_left ⟨hdiv, hmem⟩
  · rw [sharedShortAuxClassJoinedColumn_zero_of_not_right_dvd cl G A K Kt ℓ Ns Hs J β τ x y a q₂ j w hdiv,
      zero_mul]
    split_ifs <;> rfl

end
end Erdos287.PairPrimeMoment
