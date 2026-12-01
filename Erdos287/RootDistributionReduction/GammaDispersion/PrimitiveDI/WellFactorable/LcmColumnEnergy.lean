import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ProductEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LcmEnergyM26

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortLcmColumnEnergy (A N H : Finset ℕ) (K ℓ : ℕ) (G : ℝ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (scale : ℕ → ℕ → ℕ → ℤ)
    (Ks : ℕ → ℕ → ℕ → Finset ℕ) (Ws : ℕ → ℕ → ℕ → Finset ℤ) : ℝ :=
  ∑ q₁ ∈ A, ∑ q₂ ∈ A,
    if (Nat.gcd q₁ q₂ : ℝ) ≤ G then ∑ t ∈ Icc 1 K,
      ∑ k ∈ Ks q₁ q₂ t, ∑ w ∈ Ws q₁ q₂ t,
        ‖sharedShortProductColumn N H (t * ℓ * J q₁ q₂) (J q₁ q₂)
          (β q₁ q₂ t) τ z y (scale q₁ q₂ t) k w‖ ^ 2 else 0

theorem sharedShortLcmColumnEnergy_le (A N H : Finset ℕ) (K ℓ : ℕ) (G : ℝ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (scale : ℕ → ℕ → ℕ → ℤ)
    (Ks : ℕ → ℕ → ℕ → Finset ℕ) (Ws : ℕ → ℕ → ℕ → Finset ℤ)
    (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hβ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ n ∈ N, ‖β q₁ q₂ t n‖ ≤ B)
    (hscale : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, scale q₁ q₂ t ≠ 0)
    (hK : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ k ∈ Ks q₁ q₂ t, k ≠ 0)
    (hdiv : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ k ∈ Ks q₁ q₂ t, (k.divisors.card : ℝ) ≤ T) :
    sharedShortLcmColumnEnergy A N H K ℓ G J β τ z y scale Ks Ws ≤
      T * B ^ 4 * (sharedShortLcmCollisionCount A N H K G J : ℝ) := by
  unfold sharedShortLcmColumnEnergy sharedShortLcmCollisionCount
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_sum]
  apply sum_le_sum
  intro q₁ hq₁
  apply sum_le_sum
  intro q₂ hq₂
  by_cases hg : (Nat.gcd q₁ q₂ : ℝ) ≤ G
  · simp only [ite_eq_left hg, mul_sum]
    apply sum_le_sum
    intro t ht
    exact sharedShortProductColumn_collisionCount_le N H (t * ℓ * J q₁ q₂) t (J q₁ q₂)
      ⟨ℓ, by ring⟩ (β q₁ q₂ t) τ z y (scale q₁ q₂ t) (hscale q₁ hq₁ q₂ hq₂ t ht)
      (Ks q₁ q₂ t) (Ws q₁ q₂ t) B T hB hT (hβ q₁ hq₁ q₂ hq₂ t ht)
      (hK q₁ hq₁ q₂ hq₂ t ht) (hdiv q₁ hq₁ q₂ hq₂ t ht)
  · simp only [ite_eq_right hg, mul_zero, le_refl]

attribute [local irreducible] sieveDimension M26

theorem sharedShortLcmColumnEnergy_M26 {N₀ : ℝ} (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H : Finset ℕ) (Q V Y K ℓ : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (hnN : ∀ n ∈ N, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) (hKN : (K : ℝ) ≤ N₀ ^ (3 : ℕ))
    (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂)
    (S : ℝ) (hS : 0 < S) (hQY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (K : ℝ) ≤ V / S) (hYS : (Q : ℝ) ^ 2 * Y ≤ S) (hQQ : (Q : ℝ) ^ 4 ≤ S)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (scale : ℕ → ℕ → ℕ → ℤ)
    (Ks : ℕ → ℕ → ℕ → Finset ℕ) (Ws : ℕ → ℕ → ℕ → Finset ℤ)
    (hβ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ n ∈ N,
      ‖β q₁ q₂ t n‖ ≤ N₀ ^ (1 / (10 : ℝ) ^ 18))
    (hscale : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, scale q₁ q₂ t ≠ 0)
    (hKs : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ k ∈ Ks q₁ q₂ t,
      0 < k ∧ (k : ℝ) ≤ N₀ ^ (3 : ℕ)) :
    sharedShortLcmColumnEnergy A N H K ℓ (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) J
      β τ z y scale Ks Ws ≤ N₀ ^ (8 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hN₀0 := pos_of_M26_quarter_le hN₀
  let D := N₀ ^ (1 / (10 : ℝ) ^ 18)
  have hdiv : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ k ∈ Ks q₁ q₂ t,
      (k.divisors.card : ℝ) ≤ D := by
    intro q₁ hq₁ q₂ hq₂ t ht k hk
    exact divisor_card_le_tiny_rpow_M26 hN₀ (hKs q₁ hq₁ q₂ hq₂ t ht k hk).1
      (hKs q₁ hq₁ q₂ hq₂ t ht k hk).2
  calc
    _ ≤ D * D ^ 4 * (sharedShortLcmCollisionCount A N H K
        (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) J : ℝ) :=
      sharedShortLcmColumnEnergy_le A N H K ℓ _ J β τ z y scale Ks Ws D D (by positivity) (by positivity)
        hβ hscale (fun q₁ hq₁ q₂ hq₂ t ht k hk ↦ (hKs q₁ hq₁ q₂ hq₂ t ht k hk).1.ne') hdiv
    _ ≤ D * D ^ 4 * (N₀ ^ (3 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (sharedShortLcmCollisionCount_M26 hN₀ A N H Q V Y K hQ hV hK
        hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ) (by positivity)
    _ = _ := by
      dsimp [D]
      rw [← Real.rpow_mul_natCast hN₀0.le]
      rw [← mul_assoc, ← Real.rpow_add hN₀0, ← Real.rpow_add hN₀0]
      congr 2
      ring

end

end Erdos287.PairPrimeMoment
