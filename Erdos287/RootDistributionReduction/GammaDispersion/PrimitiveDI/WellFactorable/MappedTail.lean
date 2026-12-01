import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedEnergyM26
import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.RoundedTail
import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.Payment

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem sharedShortDIMappedPhysical_rounded_tail_M26 {N₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H K : Finset ℕ) (Q V Y Kt ℓ : ℕ) (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul) (hQ : 0 < Q) (hV : 0 < V) (hKt : 0 < Kt)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (hnN : ∀ n ∈ N, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) (hKN : (Kt : ℝ) ≤ N₀ ^ (3 : ℕ))
    (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂)
    (S : ℝ) (hS : 0 < S) (hQY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (Kt : ℝ) ≤ V / S) (hYS : (Q : ℝ) ^ 2 * Y ≤ S) (hQQ : (Q : ℝ) ^ 4 ≤ S)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (ha : a ≠ 0)
    (hβ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, ∀ n ∈ N,
      ‖β q₁ q₂ t n‖ ≤ N₀ ^ (1 / (10 : ℝ) ^ 18))
    (hK : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ N₀ ^ (3 : ℕ))
    (Js : Finset ℕ) (W : Finset ℤ)
    (hJs : ∀ j ∈ Js, 0 < j ∧ (j : ℝ) ≤ N₀ ^ (3 : ℕ))
    (hW : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N₀ ^ (3 : ℕ)) (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (Cs : Finset ℕ+) (D C U₀ V₀ W₀ : ℝ)
    (hD : 1 ≤ D) (hDN : D ≤ N₀) (hC : 1 ≤ C) (hCN : C ≤ N₀)
    (hU₀ : 1 ≤ U₀) (hUN : U₀ ≤ N₀) (hV₀ : 1 ≤ V₀) (hVN : V₀ ≤ N₀)
    (hW₀ : 1 ≤ W₀) (hWN : W₀ ≤ N₀)
    (hUs : ∀ u ∈ Us, (u : ℝ) ≤ 2 * U₀) (hVs : ∀ v ∈ Vs, (v : ℝ) ≤ 2 * V₀)
    (hWs : (Ws.card : ℝ) ≤ 2 * W₀)
    (hVcap : (V : ℝ) ≤ N₀ ^ (3 : ℕ)) (hYcap : (Y : ℝ) ≤ N₀ ^ (3 : ℕ)) :
    let B := fun (u v : ℕ+) (w : ℤ) ↦ sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ
      (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a Js W u v w
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs Ws Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies (secondHRoundHeight (DITail.height N₀ V₀ C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs Ws Cs B h‖ ≤ N₀ ^ (-80 : ℝ) := by
  dsimp only
  have he := sharedShortDIMappedPhysicalB_coefficientMass_M26 hN₀ A N H K Q V Y Kt ℓ hQ hV hKt
    hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ β τ z y a ha hβ hK Js W hJs hW scale leftDiv rightMul hMul Us Vs Ws
  have ht := sharedShortPhysicalBlock_rounded_tail_M26 hN₀ hD hDN hC hCN hU₀ hUN hV₀ hVN hW₀ hWN
    Us Vs Ws Cs hUs hVs hWs
    (fun u v w ↦ sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ)))
      N H J β τ z y a Js W u v w)
  apply ht.trans
  apply typeIIShared_second_tail_payment_M26 (Q := (Q : ℝ)) hN₀ (Nat.cast_nonneg V) hVcap
    (Nat.cast_nonneg Y) hYcap (by exact_mod_cast (show 1 ≤ Q from hQ))
  simpa only [DITail.omega, mul_one_div] using he

end
end Erdos287.PairPrimeMoment
