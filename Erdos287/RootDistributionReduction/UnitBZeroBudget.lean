import Erdos287.RootDistributionReduction.UnitBZero
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero
attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitBZero_short_energy_budget_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hlarge₁ : N ^ (49 / 100 : ℝ) ≤ q₁) (hlarge₂ : N ^ (49 / 100 : ℝ) ≤ q₂)
    (hL : (Nat.lcm q₁ q₂ : ℝ) ≤ N ^ 3)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0)
    (hV₁ : ∀ v ∈ V₁, v < q₁) (hV₂ : ∀ v ∈ V₂, v < q₂)
    (hcard₁ : (V₁.card : ℝ) ≤ N ^ (3 / 10 : ℝ))
    (hcard₂ : (V₂.card : ℝ) ≤ N ^ (3 / 10 : ℝ))
    (hβ₁ : ∀ v ∈ V₁, ‖β₁ v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18))
    (hβ₂ : ∀ v ∈ V₂, ‖β₂ v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18)) :
    ‖unitBZeroSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S‖ ≤ N ^ (-18 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hq : (0 : ℝ) < (q₁ : ℝ) * q₂ := by exact_mod_cast Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂)
  have hprod : N ^ (98 / 100 : ℝ) ≤ (q₁ : ℝ) * q₂ := by
    have hh := mul_le_mul hlarge₁ hlarge₂ (by positivity) (by positivity : (0 : ℝ) ≤ q₁)
    rwa [← Real.rpow_add hN0, show (49 / 100 : ℝ) + 49 / 100 = 98 / 100 by norm_num] at hh
  have hdiv := divisor_pow_le_tiny_rpow_M26 hN (NeZero.pos (Nat.lcm q₁ q₂)) hL
    (J := 2) (show 2 ≤ sieveDimension from le_trans (by decide : 2 ≤ 26) sieveDimension_ge_26)
  have hC : (N ^ DITail.omega * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2) ^ 2 ≤
      N ^ (4 / (10 : ℝ) ^ 18) := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ N ^ DITail.omega *
      ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2)
      (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ N ^ DITail.omega)) 2
    rw [← Real.rpow_add hN0, ← Real.rpow_mul_natCast hN0.le] at hh
    convert hh using 1 <;> congr 1 <;> norm_num [DITail.omega]
  have hE (V : Finset ℕ) (β : ℕ → ℂ) (hc : (V.card : ℝ) ≤ N ^ (3 / 10 : ℝ))
      (hb : ∀ v ∈ V, ‖β v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18)) :
      (∑ v ∈ V, ‖β v‖ ^ 2) ≤ N ^ (3 / 10 + 4 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ ∑ _v ∈ V, (N ^ (2 / (10 : ℝ) ^ 18)) ^ 2 :=
        sum_le_sum fun v hv ↦ pow_le_pow_left₀ (norm_nonneg _) (hb v hv) 2
      _ = (V.card : ℝ) * N ^ (4 / (10 : ℝ) ^ 18) := by
        rw [sum_const, nsmul_eq_mul, ← Real.rpow_mul_natCast hN0.le]
        norm_num
      _ ≤ N ^ (3 / 10 : ℝ) * N ^ (4 / (10 : ℝ) ^ 18) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := (Real.rpow_add hN0 _ _).symm
  have hb := unitBZeroSum_energy_M26 hN hM q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ S hS hV₁ hV₂
  have hs : ‖unitBZeroSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S‖ ^ 2 ≤ N ^ (-36 / 100 : ℝ) := by
    apply hb.trans
    calc
      _ ≤ N ^ (4 / (10 : ℝ) ^ 18) / N ^ (98 / 100 : ℝ) *
          N ^ (3 / 10 + 4 / (10 : ℝ) ^ 18) * N ^ (3 / 10 + 4 / (10 : ℝ) ^ 18) := by
        gcongr
        · exact hE V₁ β₁ hcard₁ hβ₁
        · exact hE V₂ β₂ hcard₂ hβ₂
      _ = N ^ (-38 / 100 + 12 / (10 : ℝ) ^ 18) := by
        rw [← Real.rpow_sub hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hN0.le _)).mp
  rw [← Real.rpow_mul_natCast hN0.le]
  norm_num
  convert hs using 1 <;> norm_num

end

end Erdos287.PairPrimeMoment
