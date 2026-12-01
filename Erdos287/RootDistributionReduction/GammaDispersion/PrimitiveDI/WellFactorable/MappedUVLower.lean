import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedAuxGeometry
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeUVLower

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortMappedAuxClass_uv_lower (F : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (dL dR : ℕ) (hF : 0 < F) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (ha₁g : cl.auxLeft ∣ cl.overlap) (hdL : 0 < dL) (hdR : 0 < dR)
    (A K : Finset ℕ) (Kt ℓ Q V : ℕ) (hQ : 0 < Q) (hV : 0 < V)
    (hA : A ⊆ Ico Q (2 * Q)) (hK : ∀ k ∈ K, V ^ 2 ≤ k)
    (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W : Finset ℤ) (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB (((F * cl.overlap) / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs J
      (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w ≠ 0) :
    (F : ℝ) * Q * (V : ℝ) ^ 2 / 2 ≤ (u : ℝ) * v := by
  obtain ⟨q₁, hq₁, q₂, hq₂, k, hk, t, ht, htag, hu, hv⟩ :=
    sharedShortMappedAuxClass_nonzero_geometry (F * cl.overlap) cl G dL dR ha₂ A K Kt ℓ Ns Hs J β τ x y a Js W u v w hne
  have hq₁0 := hQ.trans_le (mem_Ico.mp (hA hq₁)).1
  have hq₂0 := hQ.trans_le (mem_Ico.mp (hA hq₂)).1
  have hab := sharedShortAuxClass_product_le cl G q₁ q₂ Q hg hq₁0 hq₂0 (mem_Ico.mp (hA hq₂)).2.le htag
  have haΔ : cl.auxLeft ∣ F * cl.overlap := ha₁g.trans (dvd_mul_left cl.overlap F)
  have haq₂ : cl.auxRight ∣ q₂ := htag.2.1 ▸ Nat.gcd_dvd_right cl.overlap q₂
  have hprodNat : (u * v) * (cl.auxLeft * cl.auxRight) = F * cl.overlap * (dL * dR) * q₁ * q₂ * k := by
    rw [hu, hv, sharedShort_mapped_uv_product _ _ _ _ _ _ _ _ haΔ haq₂]
    ring
  have hprod : ((u : ℝ) * v) * ((cl.auxLeft : ℝ) * cl.auxRight) =
      (F : ℝ) * cl.overlap * ((dL * dR : ℕ) : ℝ) * q₁ * q₂ * k := by exact_mod_cast hprodNat
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hgR : (0 : ℝ) < cl.overlap := by exact_mod_cast hg
  have hdR : (1 : ℝ) ≤ ((dL * dR : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdL hdR
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have ha₁R : (0 : ℝ) < cl.auxLeft := by exact_mod_cast ha₁
  have ha₂R : (0 : ℝ) < cl.auxRight := by exact_mod_cast ha₂
  exact sharedShort_native_uv_lower hFR hgR hdR hQR hVR ha₁R ha₂R
    (by exact_mod_cast (mem_Ico.mp (hA hq₁)).1) (by exact_mod_cast (mem_Ico.mp (hA hq₂)).1)
    (by exact_mod_cast hK k hk) (by exact_mod_cast hab) hprod

end
end Erdos287.PairPrimeMoment
