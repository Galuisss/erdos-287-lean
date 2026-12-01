import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalActivity
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeTransportWindow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedUVLower
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeUVLower

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortMappedAuxClass_active_shell (F : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (dL dR : ℕ) (hF : 0 < F) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (ha₁g : cl.auxLeft ∣ cl.overlap) (hdL : 0 < dL) (hdR : 0 < dR)
    (A K : Finset ℕ) (Kt ℓ Q V : ℕ) (hQ : 0 < Q) (hV : 8 ≤ V)
    (hA : A ⊆ Ico Q (2 * Q)) (hK : ∀ k ∈ K, V ^ 2 ≤ k)
    (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W Ws : Finset ℤ) (Cs : Finset ℕ+) (ψ g : 𝓢(ℝ, ℂ)) (D C U V₀ : ℝ)
    (hU : 0 ≤ U) (hV₀ : 0 ≤ V₀)
    (hne : sharedShortPhysicalBlock ψ g D C (typeISecondWindowPNats U) (typeISecondWindowPNats V₀) Ws Cs
      (fun u v w ↦ sharedShortDIMappedPhysicalB (((F * cl.overlap) / cl.auxLeft) * dR) dL cl.auxRight A K Kt ℓ G Ns Hs J
        (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w) ≠ 0) :
    1 < U ∧ (F : ℝ) * Q * (V : ℝ) ^ 2 / 8 ≤ U * V₀ ∧ 2 ≤ U * V₀ := by
  obtain ⟨u, hu, v, hv, w, hw, hb⟩ := sharedShortPhysicalBlock_nonzero_B ψ g D C _ _ Ws Cs _ hne
  have huU := frequencyWindow_bounds hU (mem_subtype.mp hu)
  have hvV := frequencyWindow_bounds hV₀ (mem_subtype.mp hv)
  have hVpos : 0 < V := by omega
  have huv := sharedShortMappedAuxClass_uv_lower F cl G dL dR hF hg ha₁ ha₂ ha₁g hdL hdR
    A K Kt ℓ Q V hQ hVpos hA hK Ns Hs J β τ x y a Js W u v w hb
  have hshell := sharedShort_native_shell_uv_lower (Nat.cast_nonneg (u : ℕ)) (Nat.cast_nonneg (v : ℕ)) hU hV₀ huv huU.2 hvV.2
  have hscale : 0 < ((F * cl.overlap) / cl.auxLeft) * dR :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hF hg) (ha₁g.trans (dvd_mul_left cl.overlap F))) ha₁) hdR
  have hlow := sharedShortDIMappedPhysicalB_nonzero_lower _ dL cl.auxRight hscale A K Kt ℓ Q V G Ns Hs J
    (fun q hq ↦ (mem_Ico.mp (hA hq)).1) hK (sharedShortAuxClassCoefficient cl G β) τ x y a Js W u v w hb
  have hnat : V ^ 2 ≤ (u : ℕ) :=
    (Nat.le_mul_of_pos_left _ hQ).trans ((Nat.le_mul_of_pos_left _ hscale).trans hlow)
  have hreal : (V : ℝ) ^ 2 ≤ (u : ℝ) := by exact_mod_cast hnat
  have hV8 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hnum : 0 ≤ (F : ℝ) * Q * (V : ℝ) ^ 2 := by positivity
  have hcoarse : (F : ℝ) * Q * (V : ℝ) ^ 2 / 32 ≤ U * V₀ := by linarith only [hshell, hnum]
  have hV2 : (64 : ℝ) ≤ (V : ℝ) ^ 2 := by
    calc
      (64 : ℝ) = (8 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hV8 2
  have h64U : (64 : ℝ) ≤ 2 * U := hV2.trans (hreal.trans huU.2)
  exact ⟨by linarith only [h64U], hshell, sharedShort_native_shell_uv_two hF1 hQ1 hV8 hcoarse⟩

end
end Erdos287.PairPrimeMoment
