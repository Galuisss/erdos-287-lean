import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SmoothedPositiveReal
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SmoothedSplit

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortSmoothedProductSource sharedShortPhysicalCutoffMass

def sharedShortFrozenSmoothedFamily (D C : ℝ) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ) (W : Finset ℤ) (dL dR : ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) : ℂ :=
  ∑ q₂ ∈ A, ∑ q₁ ∈ A, ∑ t ∈ Icc 1 Kt,
    sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t)

theorem sharedShortFrozenSmoothedFamily_norm_sum {D : ℝ} (hD : 0 < D) (C : ℝ) (Δ : ℕ)
    (cl : SharedShortLabelClass) (G : ℝ) (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ)
    (W : Finset ℤ) (dL dR : ℕ) (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hdL : 0 < dL) (hdR : 0 < dR) (hℓ : 0 < ℓ) (hA : ∀ q ∈ A, 0 < q)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (hK : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂), p.1 * p.2 ∈ K)
    (hW : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
        (a * t) * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ q₂ ∈ A, ∑ q₁ ∈ A, ∑ t ∈ Icc 1 Kt,
      ‖sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t)‖) =
      ‖sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs W dL dR β τ x y a‖ := by
  let I := A ×ˢ (A ×ˢ Icc 1 Kt)
  let F (p : ℕ × (ℕ × ℕ)) := sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR p.2.2 ℓ p.2.1 p.1 β τ x y (a * p.2.2)
  let E (p : ℕ × (ℕ × ℕ)) :=
    sharedShortPhysicalCutoffMass D C (Δ * ((p.2.1 / cl.auxLeft) * dR)).toPNat' ((p.1 / cl.auxRight) * dL).toPNat'
      (typeISecondCompactPNats C) Ns Hs (p.2.2 * ℓ)
      (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR p.2.1 p.1)
      (sharedShortAuxClassCoefficient cl G β p.2.1 p.1 p.2.2) τ x y (a * p.2.2)
  have hJ (p : ℕ × (ℕ × ℕ)) (hp : p ∈ I) :
      0 < sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR p.2.1 p.1 :=
    sharedShortMappedClassPeriod_pos Δ cl.auxLeft cl.auxRight dL dR p.2.1 p.1 hΔ ha₁ ha₂ hdL hdR
      (hA _ (mem_product.mp (mem_product.mp hp).2).1) (hA _ (mem_product.mp hp).1)
  have he := sharedShort_sum_norm_eq_norm_sum_of_real_nonneg I F E (by
    intro p hp
    obtain ⟨hq₂, hp'⟩ := mem_product.mp hp
    obtain ⟨hq₁, ht⟩ := mem_product.mp hp'
    exact sharedShortSmoothedProductSource_phi_eq_real_mass hD C _ _ K W _ Ns Hs _ _
      (Nat.mul_pos (mem_Icc.mp ht).1 hℓ) (hJ p hp) _ τ x y _ (hK _ hq₁ _ hq₂ _ ht) (hW _ hq₁ _ hq₂ _ ht)) (by
    intro p hp
    exact sharedShortPhysicalCutoffMass_nonneg D C _ _ _ Ns Hs _ _
      (Nat.mul_pos (mem_Icc.mp (mem_product.mp (mem_product.mp hp).2).2).1 hℓ) (hJ p hp) _ τ x y _)
  simpa only [I, F, sum_product, sharedShortFrozenSmoothedFamily] using he

theorem sharedShortFrozenSmoothedFamily_split_zero (D C : ℝ) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ) (W : Finset ℤ) (hzero : 0 ∈ W) (dL dR : ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) :
    sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs W dL dR β τ x y a =
      sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs {0} dL dR β τ x y a +
      sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs (W.erase 0) dL dR β τ x y a := by
  unfold sharedShortFrozenSmoothedFamily
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q₂ hq₂
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q₁ hq₁
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  exact sharedShortSmoothedProductSource_split_zero _ _ D C _ _ K W hzero _ Ns Hs _ _ _ τ x y _

end
end Erdos287.PairPrimeMoment
