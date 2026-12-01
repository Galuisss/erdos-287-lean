import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedShellActivity
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeTransportWindow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedUVLower
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeUVLower

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortMappedAuxClass_active_model (F : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (dL dR : ℕ) (hF : 0 < F) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (ha₁g : cl.auxLeft ∣ cl.overlap) (hdL : 0 < dL) (hdR : 0 < dR)
    (A K : Finset ℕ) (Kt ℓ Q V : ℕ) (hQ : 0 < Q) (hV : 0 < V)
    (hA : A ⊆ Ico Q (2 * Q)) (hK : ∀ k ∈ K, V ^ 2 ≤ k ∧ k ≤ 4 * V ^ 2)
    (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W Ws : Finset ℤ) (Cs : Finset ℕ+) (ψ g : 𝓢(ℝ, ℂ)) (D C U V₀ : ℝ)
    (hU : 0 ≤ U) (hV₀ : 0 ≤ V₀)
    (hne : sharedShortPhysicalBlock ψ g D C (typeISecondWindowPNats U) (typeISecondWindowPNats V₀) Ws Cs
      (fun u v w ↦ sharedShortDIMappedPhysicalB (((F * cl.overlap) / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs J
        (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w) ≠ 0) :
    (Q : ℝ) * (V : ℝ) ^ 2 ≤ 2 * U ∧
      U ≤ 8 * ((((F * cl.overlap) / cl.auxLeft) * dR : ℕ) : ℝ) * Q * (V : ℝ) ^ 2 ∧
      V₀ ≤ 2 * (dL : ℝ) * Q := by
  obtain ⟨u, hu, v, hv, w, hw, hb⟩ := sharedShortPhysicalBlock_nonzero_B ψ g D C _ _ Ws Cs _ hne
  have huU := frequencyWindow_bounds hU (mem_subtype.mp hu)
  have hvV := frequencyWindow_bounds hV₀ (mem_subtype.mp hv)
  let scale := ((F * cl.overlap) / cl.auxLeft) * dR
  have hscale : 0 < scale :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hF hg) (ha₁g.trans (dvd_mul_left cl.overlap F))) ha₁) hdR
  obtain ⟨q₁, hq₁, q₂, hq₂, k, hk, t, ht, htag, hu, hv⟩ :=
    sharedShortMappedAuxClass_nonzero_geometry (F * cl.overlap) cl G dL dR ha₂ A K Kt ℓ Ns Hs J β τ x y a Js W u v w hb
  have hlo := sharedShortDIMappedPhysicalB_nonzero_lower scale dL cl.auxRight hscale A K Kt ℓ Q V G Ns Hs J
    (fun q hq ↦ (mem_Ico.mp (hA hq)).1) (fun k hk ↦ (hK k hk).1)
    (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w hb
  have hqv : Q * V ^ 2 ≤ (u : ℕ) := (Nat.le_mul_of_pos_left _ hscale).trans hlo
  have huHi : (u : ℕ) ≤ 8 * scale * Q * V ^ 2 := by
    calc
      _ = scale * (q₁ * k) := hu
      _ ≤ scale * ((2 * Q) * (4 * V ^ 2)) := Nat.mul_le_mul_left scale
        (Nat.mul_le_mul (mem_Ico.mp (hA hq₁)).2.le (hK k hk).2)
      _ = _ := by ring
  have hvHi : (v : ℕ) ≤ (2 * Q) * dL := by
    rw [hv]
    exact Nat.mul_le_mul_right dL ((Nat.div_le_self q₂ cl.auxRight).trans (mem_Ico.mp (hA hq₂)).2.le)
  have hloR : (Q : ℝ) * (V : ℝ) ^ 2 ≤ (u : ℝ) := by exact_mod_cast hqv
  have huHiR : (u : ℝ) ≤ 8 * (scale : ℝ) * Q * (V : ℝ) ^ 2 := by exact_mod_cast huHi
  have hvHiR : (v : ℝ) ≤ 2 * (dL : ℝ) * Q := by
    have he : (v : ℝ) ≤ (2 * (Q : ℝ)) * dL := by exact_mod_cast hvHi
    nlinarith only [he]
  exact ⟨hloR.trans huU.2, huU.1.trans huHiR, hvV.1.trans hvHiR⟩

end
end Erdos287.PairPrimeMoment
