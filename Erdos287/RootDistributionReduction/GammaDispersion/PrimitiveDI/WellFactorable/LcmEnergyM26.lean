import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LcmEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26

theorem sharedShort_overlap_cutoff_sq_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) ^ 2 ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := log_scale_lower_M26 hN
  have hv0 : 0 ≤ Real.log N := (by positivity : (0 : ℝ) ≤ 10 ^ 60).trans hv
  have hv1 : 1 ≤ Real.log N := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  have hsqrt : (10 : ℝ) ^ 30 ≤ Real.sqrt (Real.log N) := by
    apply (Real.le_sqrt (by positivity) hv0).mpr
    norm_num at hv ⊢
    exact hv
  have hroot : (Real.log N) ^ (1 / 16 : ℝ) ≤ Real.sqrt (Real.log N) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hmul := mul_nonneg
    (sub_nonneg.mpr ((by norm_num : (2 : ℝ) * 10 ^ 18 ≤ 10 ^ 30).trans hsqrt))
    (Real.sqrt_nonneg (Real.log N))
  have hlinear : 2 * (Real.log N) ^ (1 / 16 : ℝ) * (10 : ℝ) ^ 18 ≤ Real.log N := by
    nlinarith only [hmul, Real.sq_sqrt hv0, hroot]
  rw [pow_two, ← Real.exp_add, Real.rpow_def_of_pos (pos_of_M26_quarter_le hN)]
  apply Real.exp_le_exp.mpr
  have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 18)).mpr hlinear
  simpa only [div_eq_mul_inv, one_div, one_mul, two_mul] using hh

theorem sharedShortLcmCollisionCount_M26 {N₀ : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (A N H : Finset ℕ) (Q V Y K : ℕ) (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (hnN : ∀ n ∈ N, (n : ℝ) ≤ N₀ ^ (3 : ℕ)) (hKN : (K : ℝ) ≤ N₀ ^ (3 : ℕ))
    (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂)
    (S : ℝ) (hS : 0 < S) (hQY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (K : ℝ) ≤ V / S) (hYS : (Q : ℝ) ^ 2 * Y ≤ S) (hQQ : (Q : ℝ) ^ 4 ≤ S) :
    (sharedShortLcmCollisionCount A N H K (Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))) J : ℝ) ≤
      N₀ ^ (3 / (10 : ℝ) ^ 18) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hN₀0 := pos_of_M26_quarter_le hN₀
  let D := N₀ ^ (1 / (10 : ℝ) ^ 18)
  let G := Real.exp ((Real.log N₀) ^ (1 / 16 : ℝ))
  have hD : 1 ≤ D := Real.one_le_rpow (one_lt_of_M26_quarter_le hN₀).le (by positivity)
  have hG : 1 ≤ G := Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (one_lt_of_M26_quarter_le hN₀).le) _)
  have hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D := by
    intro n hn
    exact divisor_card_le_tiny_rpow_M26 hN₀ (hV.trans_le (mem_Ico.mp (hN hn)).1) (hnN n hn)
  have hcost : G ^ 2 * (12 * D * (1 + Real.log K)) ≤ N₀ ^ (3 / (10 : ℝ) ^ 18) := by
    calc
      _ = G ^ 2 * ((12 * (1 + Real.log K)) * D) := by ring
      _ ≤ D * (D * D) := mul_le_mul (sharedShort_overlap_cutoff_sq_M26 hN₀)
        (mul_le_mul_of_nonneg_right (typeIISharedEnergy_log_cost_M26 hN₀ K hK hKN) (by positivity))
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

end

end Erdos287.PairPrimeMoment
