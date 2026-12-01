import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyMapped
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalNatGrid
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortFrozenSmoothedFamily
  sharedShortDIMappedPhysicalB sharedShortPhysicalBlock

def sharedShortMappedNativeUs (scale : ℕ) (Js : Finset ℕ) : Finset ℕ+ :=
  ((Js.image (fun j => scale * j)).filter (0 < ·)).subtype (0 < ·)

def sharedShortMappedNativeVs (dL a₂ : ℕ) (A : Finset ℕ) : Finset ℕ+ :=
  ((A.image (fun q => (q / a₂) * dL)).filter (0 < ·)).subtype (0 < ·)

theorem sharedShortFrozenSmoothedFamily_eq_physical (D C : ℝ) (Δ : ℕ)
    (cl : SharedShortLabelClass) (G : ℝ) (A K : Finset ℕ) (Kt ℓ : ℕ)
    (Ns Hs : Finset ℕ) (W : Finset ℤ) (dL dR : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight) (haΔ : cl.auxLeft ∣ Δ)
    (hdL : 0 < dL) (hdR : 0 < dR) (hA : ∀ q ∈ A, 0 < q)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Js : Finset ℕ)
    (hJs : ∀ q ∈ A, ∀ k ∈ K, q * k ∈ Js) (hJs0 : ∀ j ∈ Js, 0 < j) :
    sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs W dL dR β τ x y a =
      sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C
        (sharedShortMappedNativeUs ((Δ / cl.auxLeft) * dR) Js)
        (sharedShortMappedNativeVs dL cl.auxRight A) W (typeISecondCompactPNats C)
        (fun u v w => sharedShortDIMappedPhysicalB ((Δ / cl.auxLeft) * dR) dL cl.auxRight A K
          Kt ℓ G Ns Hs (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR)
          (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w) := by
  have hscale := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hΔ haΔ) ha₁) hdR
  rw [sharedShortFrozenSmoothedFamily_eq_mapped D C Δ cl G A K Kt ℓ Ns Hs W dL dR
    hΔ ha₁ ha₂ haΔ hdL hdR hA β τ x y a Js hJs]
  exact (sharedShortPhysicalBlock_eq_nat_grid (DICutoff.schwartzPhi DICutoff.order)
    (DICutoff.schwartzPhi DICutoff.order) D C
    (Js.image (fun j => (Δ / cl.auxLeft) * dR * j))
    (A.image (fun q => (q / cl.auxRight) * dL)) W (typeISecondCompactPNats C)
    (sharedShortDIMappedPhysicalB ((Δ / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs
      (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR)
      (sharedShortAuxClassCoefficient cl G β) τ x y a Js W)
    (fun u _ v _ w _ hne => sharedShortDIMappedPhysicalB_nonzero_pos
      ((Δ / cl.auxLeft) * dR) dL cl.auxRight hscale hdL A K Kt ℓ G Ns Hs
      (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR)
      (sharedShortAuxClassCoefficient cl G β) τ x y a Js W hA hJs0 u v w hne)).symm

end

end Erdos287.PairPrimeMoment
