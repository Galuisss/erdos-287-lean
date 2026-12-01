import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPhysical
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SmoothedTags
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalProductMerge

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortSquaredKernelSource sharedShortProductColumn

def sharedShortFrozenSmoothedSource (D C : ℝ) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs K : Finset ℕ) (W : Finset ℤ) (dL dR t ℓ q₁ q₂ : ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℂ :=
  let J := sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂
  sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C (Δ * ((q₁ / cl.auxLeft) * dR)).toPNat' ((q₂ / cl.auxRight) * dL).toPNat'
    K W (typeISecondCompactPNats C) Ns Hs (t * ℓ * J) J
    (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale

theorem sharedShortFrozenSmoothedSource_of_not_tag (D C : ℝ) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs K : Finset ℕ) (W : Finset ℤ) (dL dR t ℓ q₁ q₂ : ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) (h : ¬sharedShortAuxClassTag cl G q₁ q₂) :
    sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y scale = 0 := by
  unfold sharedShortFrozenSmoothedSource sharedShortAuxClassCoefficient
  rw [sharedShortSmoothedProductSource_tag, ite_eq_right h]

theorem sharedShortFrozenPhysical_product_merge (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs : Finset ℕ) (dL dR t ℓ q₁ q₂ : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hdL : 0 < dL) (hdR : 0 < dR) (ht : 0 < t) (hℓ : 0 < ℓ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (R M C : Finset ℕ) (hC : ∀ c ∈ C, c ≠ 0) {D : ℝ}
    (hdiv : ∀ c ∈ C, (c.divisors.card : ℝ) ≤ D) (hmap : ∀ r ∈ R, ∀ m ∈ M, r * m ∈ C)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) (r₁ : ℕ) :
    (∑ r₂ ∈ R, ∑ m ∈ M,
      sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y scale) ≤
      D * ∑ c ∈ C,
        sharedShortNatSquaredSource c ((q₂ / cl.auxRight) * dL) (Δ * ((q₁ / cl.auxLeft) * dR)) r₁ Ns Hs (t * ℓ)
          (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂)
          (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale :=
  sharedShortNatSquaredSource_product_merge _ _ R M C Ns Hs _ _ (Nat.mul_pos ht hℓ)
    (sharedShortMappedClassPeriod_pos Δ cl.auxLeft cl.auxRight dL dR q₁ q₂ hΔ ha₁ ha₂ hdL hdR hq₁ hq₂)
    _ τ x y scale D hmap hC hdiv r₁

theorem sharedShortFrozenPhysical_wide_box_le_smoothed {D C : ℝ}
    (hD : 0 < D) (hC : 0 < C) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs K : Finset ℕ) (W : Finset ℤ) (dL dR t ℓ q₁ q₂ : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hdL : 0 < dL) (hdR : 0 < dR) (ht : 0 < t) (hℓ : 0 < ℓ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (Rphys : Finset ℕ) (Cphys : Finset ℕ+)
    (hRphys : ∀ r ∈ Rphys, D ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D)
    (hCphys : ∀ c ∈ Cphys, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hK : ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
      p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂),
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ r ∈ Rphys, ∑ c ∈ Cphys,
      sharedShortNatSquaredSource c ((q₂ / cl.auxRight) * dL) (Δ * ((q₁ / cl.auxLeft) * dR)) r Ns Hs (t * ℓ)
        (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂)
        (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale) ≤
      ‖sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y scale‖ +
      ‖sharedShortFrozenSmoothedSource D (2 * C) Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y scale‖ := by
  by_cases htag : sharedShortAuxClassTag cl G q₁ q₂
  · have hdiv₁ : cl.auxLeft ∣ q₁ := htag.1 ▸ Nat.gcd_dvd_right cl.overlap q₁
    have hdiv₂ : cl.auxRight ∣ q₂ := htag.2.1 ▸ Nat.gcd_dvd_right cl.overlap q₂
    have hu : 0 < Δ * ((q₁ / cl.auxLeft) * dR) := Nat.mul_pos hΔ
      (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq₁ hdiv₁) ha₁) hdR)
    have hv : 0 < (q₂ / cl.auxRight) * dL :=
      Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq₂ hdiv₂) ha₂) hdL
    exact sharedShortNatSquaredSource_wide_box_le_two_smoothed hD hC _ _ hu hv Rphys Cphys Ns Hs K W _ _
      (Nat.mul_pos ht hℓ) (sharedShortMappedClassPeriod_pos Δ cl.auxLeft cl.auxRight dL dR q₁ q₂
        hΔ ha₁ ha₂ hdL hdR hq₁ hq₂) _ τ x y scale hRphys hCphys hK hW
  · rw [sharedShortFrozenSmoothedSource_of_not_tag D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y scale htag,
      sharedShortFrozenSmoothedSource_of_not_tag D (2 * C) Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y scale htag]
    unfold sharedShortAuxClassCoefficient
    simp only [ite_eq_right htag, sharedShortNatSquaredSource_zero, sum_const_zero, norm_zero, zero_add, le_refl]

end
end Erdos287.PairPrimeMoment
