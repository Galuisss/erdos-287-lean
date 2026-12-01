import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalPhysicalKernel
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenJoined
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPositiveFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortProductColumn sharedShortDIMappedPhysicalB
  sharedShortDIJoinedColumn sharedShortNatPhysicalKernel

theorem sharedShortFrozenSmoothedFamily_eq_mapped (D C : ℝ) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ) (W : Finset ℤ) (dL dR : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight) (haΔ : cl.auxLeft ∣ Δ)
    (hdL : 0 < dL) (hdR : 0 < dR) (hA : ∀ q ∈ A, 0 < q)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (hJs : ∀ q ∈ A, ∀ k ∈ K, q * k ∈ Js) :
    sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs W dL dR β τ x y a =
      ∑ u ∈ Js.image (fun j ↦ ((Δ / cl.auxLeft) * dR) * j),
        ∑ v ∈ A.image (fun q₂ ↦ (q₂ / cl.auxRight) * dL), ∑ w ∈ W,
          sharedShortDIMappedPhysicalB ((Δ / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs
            (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR)
            (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w *
          sharedShortNatPhysicalKernel (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
            D C (typeISecondCompactPNats C) u v w := by
  let J := sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR
  let smap := (Δ / cl.auxLeft) * dR
  let F : ℕ → ℕ → ℤ → ℂ := sharedShortNatPhysicalKernel
    (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondCompactPNats C)
  have hsmap : 0 < smap := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hΔ haΔ) ha₁) hdR
  have heach (q₂ : ℕ) (hq₂ : q₂ ∈ A) :
      (∑ q₁ ∈ A, ∑ t ∈ Icc 1 Kt,
        sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t)) =
      ∑ j ∈ Js, ∑ w ∈ W,
        sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ j w *
          F (smap * j) ((q₂ / cl.auxRight) * dL) w := by
    calc
      _ = ∑ q₁ ∈ A, ∑ t ∈ Icc 1 Kt, ∑ k ∈ K, ∑ w ∈ W,
          sharedShortProductColumn Ns Hs (t * ℓ * J q₁ q₂) (J q₁ q₂)
            (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y (a * t) k w *
              F (smap * (q₁ * k)) ((q₂ / cl.auxRight) * dL) w := by
        apply sum_congr rfl
        intro q₁ hq₁
        apply sum_congr rfl
        intro t ht
        exact sharedShortFrozenSmoothedSource_eq_nat_kernel D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂
          hΔ ha₁ ha₂ haΔ hdL hdR (hA q₁ hq₁) (hA q₂ hq₂) β τ x y a
      _ = ∑ q₁ ∈ A, ∑ k ∈ K, ∑ w ∈ W, ∑ t ∈ Icc 1 Kt,
          sharedShortProductColumn Ns Hs (t * ℓ * J q₁ q₂) (J q₁ q₂)
            (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y (a * t) k w *
              F (smap * (q₁ * k)) ((q₂ / cl.auxRight) * dL) w := by
        apply sum_congr rfl
        intro q₁ hq₁
        rw [sum_comm]
        apply sum_congr rfl
        intro k hk
        exact sum_comm
      _ = ∑ w ∈ W, ∑ q₁ ∈ A, ∑ k ∈ K, ∑ t ∈ Icc 1 Kt,
          sharedShortProductColumn Ns Hs (t * ℓ * J q₁ q₂) (J q₁ q₂)
            (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y (a * t) k w *
              F (smap * (q₁ * k)) ((q₂ / cl.auxRight) * dL) w := by
        rw [sum_comm_cycle, sum_comm_cycle]
      _ = ∑ w ∈ W, ∑ j ∈ Js,
          sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ j w *
            F (smap * j) ((q₂ / cl.auxRight) * dL) w := by
        apply sum_congr rfl
        intro w hw
        exact sharedShortAuxClass_product_joined cl G A K Kt ℓ Ns Hs J β τ x y a q₂ w Js hJs
          (fun j ↦ F (smap * j) ((q₂ / cl.auxRight) * dL) w)
      _ = _ := sum_comm
  calc
    _ = ∑ q₂ ∈ A, ∑ j ∈ Js, ∑ w ∈ W,
        sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ j w *
          F (smap * j) ((q₂ / cl.auxRight) * dL) w := sum_congr rfl heach
    _ = _ := (sharedShortAuxClass_mapped_pairing cl G smap dL hsmap hdL ha₂
      A K Kt ℓ Ns Hs J β τ x y a Js W F).symm

end
end Erdos287.PairPrimeMoment
