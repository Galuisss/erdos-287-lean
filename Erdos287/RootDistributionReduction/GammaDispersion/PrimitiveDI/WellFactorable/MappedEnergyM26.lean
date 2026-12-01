import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedMass
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedEnergyM26

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

attribute [local irreducible] sieveDimension M26 sharedShortDIJoinedColumn

theorem sharedShortDIMappedPhysicalCoefficient_energy_M26 {N₀ U₀ V₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H K : Finset ℕ) (Q V Y Kt ℓ : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hKt : 0 < Kt)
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
    (hW : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N₀ ^ (3 : ℕ))
    (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul) (P : ℝ) (negativeW : Bool) :
    columnEnergy P (sharedShortDIMappedPhysicalCoefficient (U := U₀) (V := V₀) scale leftDiv rightMul negativeW
      A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a Js W) ≤
      N₀ ^ (10 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  apply (sharedShortDIMappedPhysicalCoefficient_energy_le P scale leftDiv rightMul hMul negativeW
    A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a Js W).trans
  exact sharedShortDIJoinedColumn_energy_M26 hN₀ A N H K Q V Y Kt ℓ hQ hV hKt
    hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ β τ z y a ha hβ hK Js W hJs hW

theorem sharedShortDIMappedPhysicalB_coefficientMass_M26 {N₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H K : Finset ℕ) (Q V Y Kt ℓ : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hKt : 0 < Kt)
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
    (hW : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N₀ ^ (3 : ℕ))
    (scale leftDiv rightMul : ℕ) (hMul : 0 < rightMul) (Us Vs : Finset ℕ+) (Ws : Finset ℤ) :
    DITail.coefficientMass Us Vs Ws
      (fun u v w ↦ sharedShortDIMappedPhysicalB scale leftDiv rightMul
        A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a Js W u v w) ≤
      N₀ ^ (10 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  apply (sharedShortDIMappedPhysicalB_coefficientMass_le scale leftDiv rightMul hMul
    A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a Js W Us Vs Ws).trans
  exact sharedShortDIJoinedColumn_energy_M26 hN₀ A N H K Q V Y Kt ℓ hQ hV hKt
    hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ β τ z y a ha hβ hK Js W hJs hW

end
end Erdos287.PairPrimeMoment
