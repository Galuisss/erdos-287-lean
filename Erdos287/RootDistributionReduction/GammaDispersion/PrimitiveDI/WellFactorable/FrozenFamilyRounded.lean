import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedInitial
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalRounded

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortDIMappedPhysicalB

theorem sharedShortFrozenSmoothedFamily_sub_zero_rounded (D C : ℝ) (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ) (W : Finset ℤ) (hzero : 0 ∈ W) (dL dR : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight) (haΔ : cl.auxLeft ∣ Δ)
    (hdL : 0 < dL) (hdR : 0 < dR) (hA : ∀ q ∈ A, 0 < q)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (hJs : ∀ q ∈ A, ∀ k ∈ K, q * k ∈ Js) (hJs0 : ∀ j ∈ Js, 0 < j)
    (Ju Jv Jw : ℕ)
    (hU : ∀ j ∈ Js, ((Δ / cl.auxLeft) * dR) * j ≤ secondHWindowEnd Ju)
    (hV : ∀ q ∈ A, (q / cl.auxRight) * dL ≤ secondHWindowEnd Jv)
    (hW : W.erase 0 ⊆ (DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0) :
    sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs W dL dR β τ x y a -
      sharedShortFrozenSmoothedFamily D C Δ cl G A K Kt ℓ Ns Hs {0} dL dR β τ x y a =
      ∑ ju ∈ range (Ju + 1), ∑ jv ∈ range (Jv + 1), ∑ negativeW : Bool, ∑ jw ∈ range (Jw + 1),
        sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C (typeISecondWindowPNats (secondHWindowScale ju)) (typeISecondWindowPNats (secondHWindowScale jv))
          (sharedShortSignedWindow negativeW (secondHWindowScale jw)) (typeISecondCompactPNats C)
          (fun u v w ↦ sharedShortDIMappedPhysicalB ((Δ / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs
            (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR)
            (sharedShortAuxClassCoefficient cl G β) τ x y a Js (W.erase 0) u v w) := by
  have hscale : 0 < (Δ / cl.auxLeft) * dR := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hΔ haΔ) ha₁) hdR
  rw [sharedShortFrozenSmoothedFamily_split_zero D C Δ cl G A K Kt ℓ Ns Hs W hzero dL dR β τ x y a,
    add_sub_cancel_left]
  rw [sharedShortFrozenSmoothedFamily_eq_physical D C Δ cl G A K Kt ℓ Ns Hs (W.erase 0) dL dR
    hΔ ha₁ ha₂ haΔ hdL hdR hA β τ x y a Js hJs hJs0]
  rw [sharedShortDIMappedPhysicalBlock_initial_completion _ _ D C _ dL cl.auxRight ha₂ A K Kt ℓ G Ns Hs
    _ _ τ x y a Js (W.erase 0) _ _ (secondHWindowEnd Ju) (secondHWindowEnd Jv) hU hV hW]
  exact sharedShortPhysicalBlock_initial_rounded _ _ D C Ju Jv Jw _ _

end
end Erdos287.PairPrimeMoment
