import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.ClassicalDI.IntervalMean.Constants
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedEnergyM26

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem lcmCollisionCount_M0 {N₀ : ℝ}
    (hN₀ : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (G : ℝ) (hG : 1 ≤ G) (hGsq : G ^ 2 ≤ N₀ ^ (1 / (10 : ℝ) ^ 18))
    (A N H : Finset ℕ) (Q V Y K : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (hnN : ∀ n ∈ N, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) (hKN : (K : ℝ) ≤ N₀ ^ (3 : ℕ))
    (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂)
    (S : ℝ) (hS : 0 < S) (hQY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (K : ℝ) ≤ V / S) (hYS : (Q : ℝ) ^ 2 * Y ≤ S) (hQQ : (Q : ℝ) ^ 4 ≤ S) :
    (sharedShortLcmCollisionCount A N H K G J : ℝ) ≤
      N₀ ^ (3 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hNold := Threshold.legacy_quarter_le hN₀
  have hN₀0 := pos_of_M26_quarter_le hNold
  let D := N₀ ^ (1 / (10 : ℝ) ^ 18)
  have hD : 1 ≤ D := Real.one_le_rpow (one_lt_of_M26_quarter_le hNold).le (by positivity)
  have hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D := by
    intro n hn
    exact divisor_card_le_tiny_rpow_M26 hNold (hV.trans_le (mem_Ico.mp (hN hn)).1) (hnN n hn)
  have hcost : G ^ 2 * (12 * D * (1 + Real.log K)) ≤ N₀ ^ (3 / (10 : ℝ) ^ 18) := by
    calc
      _ = G ^ 2 * ((12 * (1 + Real.log K)) * D) := by ring
      _ ≤ D * (D * D) := mul_le_mul hGsq
        (mul_le_mul_of_nonneg_right (typeIISharedEnergy_log_cost_M26 hNold K hK hKN) (by positivity))
        (by positivity) (by positivity)
      _ = _ := by
        dsimp [D]
        rw [← Real.rpow_add hN₀0, ← Real.rpow_add hN₀0]
        congr 1
        ring
  calc
    _ ≤ G ^ 2 * (12 * D * (1 + Real.log K) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      sharedShortLcmCollisionCount_bound A N H Q V Y K hQ hV hK hA hN hH D G hD hG hdiv J hJ
        S hS hQY hKS hYS hQQ
    _ = (G ^ 2 * (12 * D * (1 + Real.log K))) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)


theorem lcmColumnEnergy_M0 {N₀ : ℝ} (hN₀ : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (G : ℝ) (hG : 1 ≤ G) (hGsq : G ^ 2 ≤ N₀ ^ (1 / (10 : ℝ) ^ 18))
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
    sharedShortLcmColumnEnergy A N H K ℓ G J
      β τ z y scale Ks Ws ≤ N₀ ^ (8 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hNold := Threshold.legacy_quarter_le hN₀
  have hN₀0 := pos_of_M26_quarter_le hNold
  let D := N₀ ^ (1 / (10 : ℝ) ^ 18)
  have hdiv : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 K, ∀ k ∈ Ks q₁ q₂ t,
      (k.divisors.card : ℝ) ≤ D := by
    intro q₁ hq₁ q₂ hq₂ t ht k hk
    exact divisor_card_le_tiny_rpow_M26 hNold (hKs q₁ hq₁ q₂ hq₂ t ht k hk).1
      (hKs q₁ hq₁ q₂ hq₂ t ht k hk).2
  calc
    _ ≤ D * D ^ 4 * (sharedShortLcmCollisionCount A N H K
        G J : ℝ) :=
      sharedShortLcmColumnEnergy_le A N H K ℓ _ J β τ z y scale Ks Ws D D (by positivity) (by positivity)
        hβ hscale (fun q₁ hq₁ q₂ hq₂ t ht k hk ↦ (hKs q₁ hq₁ q₂ hq₂ t ht k hk).1.ne') hdiv
    _ ≤ D * D ^ 4 * (N₀ ^ (3 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (lcmCollisionCount_M0 hN₀ G hG hGsq A N H Q V Y K hQ hV hK
        hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ) (by positivity)
    _ = _ := by
      dsimp [D]
      rw [← Real.rpow_mul_natCast hN₀0.le]
      rw [← mul_assoc, ← Real.rpow_add hN₀0, ← Real.rpow_add hN₀0]
      congr 2
      ring


theorem joinedColumnEnergy_M0 {N₀ : ℝ}
    (hN₀ : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (G : ℝ) (hG : 1 ≤ G) (hGsq : G ^ 2 ≤ N₀ ^ (1 / (10 : ℝ) ^ 18))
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
    (hW : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N₀ ^ (3 : ℕ)) :
    (∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W,
      ‖sharedShortDIJoinedColumn A K Kt ℓ G
        N H J β τ z y a v j w‖ ^ 2) ≤
      N₀ ^ (10 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hNold := Threshold.legacy_quarter_le hN₀
  have hN₀0 := pos_of_M26_quarter_le hNold
  let D := N₀ ^ (1 / (10 : ℝ) ^ 18)
  have hjdiv : ∀ j ∈ Js, (j.divisors.card : ℝ) ≤ D := fun j hj ↦
    divisor_card_le_tiny_rpow_M26 hNold (hJs j hj).1 (hJs j hj).2
  have hwdiv : ∀ w ∈ W, (w.natAbs.divisors.card : ℝ) ≤ D := fun w hw ↦
    divisor_card_le_tiny_rpow_M26 hNold (Int.natAbs_pos.mpr (hW w hw).1) (hW w hw).2
  have hscale : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, a * (t : ℤ) ≠ 0 := by
    intro q₁ hq₁ q₂ hq₂ t ht
    have ht0 : 0 < t := (mem_Icc.mp ht).1
    exact mul_ne_zero ha (by exact_mod_cast ht0.ne')
  calc
    _ ≤ D * D * sharedShortLcmColumnEnergy A N H Kt ℓ
        G J β τ z y
        (fun _ _ t ↦ a * t) (fun _ _ _ ↦ K) (fun _ _ _ ↦ W) :=
      sharedShortDIJoinedColumn_energy_le A K Kt ℓ _ N H J β τ z y a Js W D D
        (by positivity) (by positivity) (fun j hj ↦ (hJs j hj).1.ne') (fun w hw ↦ (hW w hw).1) hjdiv hwdiv
    _ ≤ D * D * (N₀ ^ (8 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (lcmColumnEnergy_M0 hN₀ G hG hGsq A N H Q V Y Kt ℓ hQ hV hKt
        hA hN hH hnN hKN J hJ S hS hQY hKS hYS hQQ β τ z y (fun _ _ t ↦ a * t)
        (fun _ _ _ ↦ K) (fun _ _ _ ↦ W) hβ hscale (fun _ _ _ _ _ _ k hk ↦ hK k hk)) (by positivity)
    _ = _ := by
      dsimp [D]
      rw [← mul_assoc, ← Real.rpow_add hN₀0, ← Real.rpow_add hN₀0]
      congr 2
      ring



/-- The overlap cutoff at the actual inner scale. -/
def overlapCutoff (x : ℝ) : ℝ := Real.exp ((Real.log x) ^ (1 / 16 : ℝ))

theorem overlapCutoff_one_le {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    1 ≤ overlapCutoff x :=
  Real.one_le_exp (Real.rpow_nonneg
    (Real.log_nonneg (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le) _)

theorem overlapCutoff_sq_le {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    overlapCutoff x ^ 2 ≤ x ^ IntervalMean.v := by
  exact sharedShort_overlap_cutoff_sq_M26 (Threshold.legacy_quarter_le hx)


end
end Erdos287.ClassicalDI.SharedShort
