import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassAuxProduct

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortMappedAuxClass_nonzero_geometry (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (dL dR : ℕ) (ha₂ : 0 < cl.auxRight) (A K : Finset ℕ) (Kt ℓ : ℕ) (Ns Hs : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W : Finset ℤ) (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB ((Δ / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs J
      (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w ≠ 0) :
    ∃ q₁ ∈ A, ∃ q₂ ∈ A, ∃ k ∈ K, ∃ t ∈ Icc 1 Kt,
      sharedShortAuxClassTag cl G q₁ q₂ ∧
      u = ((Δ / cl.auxLeft) * dR) * (q₁ * k) ∧ v = (q₂ / cl.auxRight) * dL := by
  let scale := (Δ / cl.auxLeft) * dR
  let q₂ := (v / dL) * cl.auxRight
  have hd := sharedShortDIMappedPhysicalB_nonzero_data scale dL cl.auxRight A K Kt ℓ G Ns Hs J
    (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w hne
  have hj := sharedShortDIMappedPhysicalB_nonzero_joined scale dL cl.auxRight A K Kt ℓ G Ns Hs J
    (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w hne
  obtain ⟨q₁, hq₁, k, hk, t, ht, hprod, hg, hc⟩ := sharedShortDIJoinedColumn_nonzero_product A K Kt ℓ G Ns Hs J
    (sharedShortAuxClassCoefficient cl G β) τ x y a q₂ (u / scale) w hj
  have htag := sharedShortAuxClassColumn_nonzero_tag cl G Ns Hs (t * ℓ * J q₁ q₂) (J q₁ q₂) β q₁ q₂ t τ x y (a * t) k w hc
  have hu : u = scale * (q₁ * k) := by rw [hprod, Nat.mul_div_cancel' hd.1]
  have hv : v = (q₂ / cl.auxRight) * dL := by
    dsimp only [q₂]
    rw [Nat.mul_div_cancel _ ha₂, Nat.div_mul_cancel hd.2.1]
  exact ⟨q₁, hq₁, q₂, hd.2.2.1, k, hk, t, ht, htag, hu, hv⟩

end
end Erdos287.PairPrimeMoment
