import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy
import Erdos287.DivisorPointwise
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26

theorem typeIISharedEnergy_log_cost_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (K : ℕ) (hK : 0 < K)
    (hKN : (K : ℝ) ≤ N ^ (3 : ℕ)) :
    12 * (1 + Real.log K) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hL := one_le_log_of_M26_quarter_le hN
  have hlog := Real.log_le_log (by exact_mod_cast hK : (0 : ℝ) < K) hKN
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hp := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
  simp only [pow_one] at hp
  exact (show 12 * (1 + Real.log K) ≤ 100 * Real.log N by linarith only [hL, hlog]).trans hp

theorem typeIISharedAuxiliaryCollisionCount_M26 {N₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H : Finset ℕ) (Q V Y K : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (hnN : ∀ n ∈ N, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) (hKN : (K : ℝ) ≤ N₀ ^ (3 : ℕ))
    (S : ℝ) (hS : 0 < S) (hKY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (K : ℝ) ≤ V / S) (hQY : (Q : ℝ) ^ 2 * Y ≤ S)
    (hQQ : (Q : ℝ) ^ 4 ≤ S) :
    (typeIISharedAuxiliaryCollisionCount A N H K : ℝ) ≤
      N₀ ^ (2 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hN₀0 := pos_of_M26_quarter_le hN₀
  have hD : 1 ≤ N₀ ^ (1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN₀).le (by positivity)
  have hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ N₀ ^ (1 / (10 : ℝ) ^ 18) := by
    intro n hn
    exact divisor_card_le_tiny_rpow_M26 hN₀ (hV.trans_le (mem_Ico.mp (hN hn)).1) (hnN n hn)
  have hh := typeIISharedAuxiliaryCollisionCount_bound A N H Q V Y K hQ hV hK hA hN hH
    (N₀ ^ (1 / (10 : ℝ) ^ 18)) hD hdiv S hS hKY hKS hQY hQQ
  calc
    _ ≤ _ := hh
    _ = (12 * (1 + Real.log K)) * N₀ ^ (1 / (10 : ℝ) ^ 18) *
        ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by ring
    _ ≤ N₀ ^ (1 / (10 : ℝ) ^ 18) * N₀ ^ (1 / (10 : ℝ) ^ 18) *
        ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (typeIISharedEnergy_log_cost_M26 hN₀ K hK hKN) (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN₀0,
        show (1 / (10 : ℝ) ^ 18 + 1 / (10 : ℝ) ^ 18) = 2 / (10 : ℝ) ^ 18 by ring]

theorem typeIISharedZeroCount_M26 {N₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀) (N H : Finset ℕ) (V Y : ℕ)
    (hV : 0 < V) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (hnN : ∀ n ∈ N, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) :
    (typeIISharedZeroCount N H : ℝ) ≤ N₀ ^ (2 / (10 : ℝ) ^ 18) * V * Y := by
  have hN₀0 := pos_of_M26_quarter_le hN₀
  have htwo : (2 : ℝ) ≤ N₀ ^ (1 / (10 : ℝ) ^ 18) := by
    have hp := regular_polylog_budget_M26 hN₀ (J := 1) (by norm_num)
    simp only [pow_one] at hp
    exact (show (2 : ℝ) ≤ 100 * Real.log N₀ by linarith only [one_le_log_of_M26_quarter_le hN₀]).trans hp
  have hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ N₀ ^ (1 / (10 : ℝ) ^ 18) := by
    intro n hn
    exact divisor_card_le_tiny_rpow_M26 hN₀ (hV.trans_le (mem_Ico.mp (hN hn)).1) (hnN n hn)
  calc
    _ ≤ 2 * N₀ ^ (1 / (10 : ℝ) ^ 18) * V * Y :=
      typeIISharedZeroCount_bound N H V Y hV hN hH _ (by positivity) hdiv
    _ ≤ (N₀ ^ (1 / (10 : ℝ) ^ 18) * N₀ ^ (1 / (10 : ℝ) ^ 18)) * V * Y := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_add hN₀0,
        show (1 / (10 : ℝ) ^ 18 + 1 / (10 : ℝ) ^ 18) = 2 / (10 : ℝ) ^ 18 by ring]

end
end Erdos287.PairPrimeMoment
