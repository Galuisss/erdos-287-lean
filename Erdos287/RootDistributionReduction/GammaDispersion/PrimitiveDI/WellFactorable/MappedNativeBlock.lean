import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeBlockBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear SpectralProbe
open scoped Classical

attribute [local irreducible] sieveDimension M26 sharedShortDIMappedPhysicalB sharedShortDIJoinedColumn

theorem sharedShortDIMappedPhysical_source_native_bound_M26 {N₀ U v D C P T Yrad R b : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀) (κ : ℕ)
    (hU : 1 < U) (hv : 1 ≤ v) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 < T)
    (hY : 100 * Real.exp 6 ≤ Yrad)
    (hscale : Yrad = v * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T)))
    (hgap : ∀ (L : ℕ+) (s : ℝ) (I : Finset ℤ) (hI : ∀ m ∈ I, m ≠ 0), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s I hI)
    (negativeH negativeW : Bool) (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul)
    (A Ns Hs K : Finset ℕ) (Q V Hcap Kt ℓ : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hKt : 0 < Kt)
    (hA : A ⊆ Ico Q (2 * Q)) (hNs : Ns ⊆ Ico V (2 * V)) (hHs : Hs ⊆ Icc 1 Hcap)
    (hnN : ∀ n ∈ Ns, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) (hKN : (Kt : ℝ) ≤ N₀ ^ (3 : ℕ))
    (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂)
    (S : ℝ) (hS : 0 < S) (hQH : (Q : ℝ) ^ 2 ≤ Hcap)
    (hKS : (Kt : ℝ) ≤ V / S) (hHS : (Q : ℝ) ^ 2 * Hcap ≤ S) (hQQ : (Q : ℝ) ^ 4 ≤ S)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (ha : a ≠ 0)
    (hβ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, ∀ n ∈ Ns, ‖β q₁ q₂ t n‖ ≤ N₀ ^ DITail.omega)
    (hK : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ N₀ ^ (3 : ℕ))
    (Js : Finset ℕ) (W : Finset ℤ)
    (hJs : ∀ j ∈ Js, 0 < j ∧ (j : ℝ) ≤ N₀ ^ (3 : ℕ))
    (hW : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N₀ ^ (3 : ℕ))
    (hR : 0 ≤ R) (hb : 1 ≤ b) (hbN : b ≤ N₀ ^ ((κ : ℝ) * DITail.omega))
    (hYN : Yrad ≤ N₀ ^ (3 : ℕ)) (hUVN : U * v ≤ N₀ ^ (3 : ℕ))
    (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v)
    (hUl : (Q : ℝ) * (V : ℝ) ^ 2 ≤ b * U) (hUu : U ≤ b * Q * (V : ℝ) ^ 2) (hvu : v ≤ b * Q)
    (hDu : D ≤ b * R) (hCu : C ≤ b * R * V) :
    ‖sharedShortJointSignedBlock D C P T U v negativeH negativeW
      (sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ)))
        Ns Hs J β τ x y a Js W)‖ ≤
      N₀ ^ ((8 + 4 * (κ : ℝ)) * DITail.omega) * (Q : ℝ) * R * (V : ℝ) ^ (7 / 2 : ℝ) * Hcap *
        max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have he := sharedShortDIMappedPhysical_source_fixed_bound hU hv hD hC hP hT hY hscale hgap
    negativeH negativeW scale leftDiv rightMul A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) Ns Hs J β τ x y a Js W
  have hE := sharedShortDIMappedPhysicalCoefficient_energy_M26 (U₀ := U) (V₀ := v) hN₀ A Ns Hs K Q V Hcap Kt ℓ hQ hV hKt
    hA hNs hHs hnN hKN J hJ S hS hQH hKS hHS hQQ β τ x y a ha hβ hK Js W hJs hW
    scale leftDiv rightMul hMul T negativeW
  have hY1 : 1 ≤ Yrad := by
    have hh : 1 ≤ (100 : ℝ) * Real.exp 6 := by nlinarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)]
    exact hh.trans hY
  apply he.trans
  apply sharedShort_fixed_block_with_joined_energy_M26 hN₀ κ (by exact_mod_cast hQ) hR
    (by exact_mod_cast hV) hU hv hD hC hP hT.le hY1 hb hbN hYN hUVN hTL hP₀L hUl hUu hvu hDu hCu (Nat.cast_nonneg Hcap)
  simpa only [DITail.omega, mul_one_div] using hE

end
end Erdos287.PairPrimeMoment
