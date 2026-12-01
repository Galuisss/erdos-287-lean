import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedCoefficient

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

attribute [local irreducible] sieveDimension M26

theorem sharedShortDIPhysicalCoefficient_energy_M26 {N₀ U₀ V₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H K : Finset ℕ) (Q V Y Kt ℓ Δ : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hKt : 0 < Kt)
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
    (hW : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N₀ ^ (3 : ℕ)) (P : ℝ) (negativeW : Bool) :
    columnEnergy P (sharedShortDIPhysicalCoefficient (U := U₀) (V := V₀) Δ negativeW
      A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a Js W) ≤
      N₀ ^ (10 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hN₀0 := pos_of_M26_quarter_le hN₀
  let D := N₀ ^ (1 / (10 : ℝ) ^ 18)
  have hjdiv : ∀ j ∈ Js, (j.divisors.card : ℝ) ≤ D := fun j hj ↦
    divisor_card_le_tiny_rpow_M26 hN₀ (hJs j hj).1 (hJs j hj).2
  have hwdiv : ∀ w ∈ W, (w.natAbs.divisors.card : ℝ) ≤ D := fun w hw ↦
    divisor_card_le_tiny_rpow_M26 hN₀ (Int.natAbs_pos.mpr (hW w hw).1) (hW w hw).2
  have hscale : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, a * (t : ℤ) ≠ 0 := by
    intro q₁ hq₁ q₂ hq₂ t ht
    have ht0 : 0 < t := (mem_Icc.mp ht).1
    exact mul_ne_zero ha (by exact_mod_cast ht0.ne')
  calc
    _ ≤ ∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W,
        ‖sharedShortDIJoinedColumn A K Kt ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) N H J β τ z y a v j w‖ ^ 2 :=
      sharedShortDIPhysicalCoefficient_energy_le P Δ negativeW A K Kt ℓ _ N H J β τ z y a Js W
    _ ≤ D * D * sharedShortLcmColumnEnergy A N H Kt ℓ
        (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) J β τ z y
        (fun _ _ t ↦ a * t) (fun _ _ _ ↦ K) (fun _ _ _ ↦ W) :=
      sharedShortDIJoinedColumn_energy_le A K Kt ℓ _ N H J β τ z y a Js W D D
        (by positivity) (by positivity) (fun j hj ↦ (hJs j hj).1.ne') (fun w hw ↦ (hW w hw).1) hjdiv hwdiv
    _ ≤ D * D * (N₀ ^ (8 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (sharedShortLcmColumnEnergy_M26 hN₀ A N H Q V Y Kt ℓ hQ hV hKt
        hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ β τ z y (fun _ _ t ↦ a * t)
        (fun _ _ _ ↦ K) (fun _ _ _ ↦ W) hβ hscale (fun _ _ _ _ _ _ k hk ↦ hK k hk)) (by positivity)
    _ = _ := by
      dsimp [D]
      rw [← mul_assoc, ← Real.rpow_add hN₀0, ← Real.rpow_add hN₀0]
      congr 2
      ring

end

end Erdos287.PairPrimeMoment
