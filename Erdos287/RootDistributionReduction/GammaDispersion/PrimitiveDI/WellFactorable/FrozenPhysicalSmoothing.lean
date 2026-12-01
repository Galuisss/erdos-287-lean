import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PNatImageSum

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] DICutoff.order sharedShortNatSquaredSource sharedShortFrozenPhysicalSource

theorem sharedShortFrozenPhysical_box_le_smoothed {D C B : ℝ}
    (hD : 0 < D) (hC : 0 < C) (hB : 0 ≤ B) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs K : Finset ℕ) (W : Finset ℤ) (dL dR t ℓ q₁ q₂ : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hdL : 0 < dL) (hdR : 0 < dR) (ht : 0 < t) (hℓ : 0 < ℓ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (R₁ R₂ Ms : Finset ℕ) (Cs : Finset ℕ+)
    (hR₁ : ∀ r ∈ R₁, D ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D)
    (hCs : ∀ c ∈ Cs, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C)
    (hmap : ∀ r ∈ R₂, ∀ m ∈ Ms, r * m ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)))
    (hdiv : ∀ c ∈ Cs, (c.val.divisors.card : ℝ) ≤ B)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (hK : ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
        a * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, ∑ m ∈ Ms,
      sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y a) ≤
      B * (‖sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y a‖ +
        ‖sharedShortFrozenSmoothedSource D (2 * C) Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y a‖) := by
  let V := (q₂ / cl.auxRight) * dL
  let U := Δ * ((q₁ / cl.auxLeft) * dR)
  let J := sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂
  have hzero : ∀ c ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)), c ≠ 0 := by
    intro c hc
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hc
    exact c.pos.ne'
  have hdiv' : ∀ c ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)), (c.divisors.card : ℝ) ≤ B := by
    intro c hc
    obtain ⟨cc, hcc, heq⟩ := mem_image.mp hc
    rw [← heq]
    exact hdiv cc hcc
  calc
    _ ≤ ∑ r₁ ∈ R₁, B * ∑ c ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)),
        sharedShortNatSquaredSource c V U r₁ Ns Hs (t * ℓ) J (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y a := by
      apply sum_le_sum
      intro r₁ hr₁
      exact sharedShortFrozenPhysical_product_merge Δ cl G Ns Hs dL dR t ℓ q₁ q₂ hΔ ha₁ ha₂ hdL hdR ht hℓ hq₁ hq₂
        R₂ Ms _ hzero hdiv' hmap β τ x y a r₁
    _ = B * ∑ r₁ ∈ R₁, ∑ c ∈ Cs,
        sharedShortNatSquaredSource c V U r₁ Ns Hs (t * ℓ) J (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y a := by
      simp only [sharedShort_pnat_image_sum, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sharedShortFrozenPhysical_wide_box_le_smoothed hD hC Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂
        hΔ ha₁ ha₂ hdL hdR ht hℓ hq₁ hq₂ R₁ Cs hR₁ hCs β τ x y a hK hW) hB

end
end Erdos287.PairPrimeMoment
