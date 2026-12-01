import Erdos287.RootDistributionReduction.CutoffFourierBudget
import Erdos287.RootDistributionReduction.KloostermanScale

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem finiteFrequencies_card (H : ℕ) : (DIPoisson.finiteFrequencies H).card = 2 * H + 1 := by
  simp only [DIPoisson.finiteFrequencies, Int.card_Icc]
  omega

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem doubleRootFrequency_card_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hq₁ : (q₁ : ℝ) ≤ N ^ (3 : ℕ)) (hq₂ : (q₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    ((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).card : ℝ) ≤ N ^ (10 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hbig : (100 : ℝ) ≤ N := by
    have hh := log_scale_lower_M26 hN
    have hl := Real.log_le_self hN0.le
    linarith only [hh, hl]
  have hL : (Nat.lcm q₁ q₂ : ℝ) ≤ N ^ (6 : ℕ) := by
    calc
      _ ≤ (q₁ : ℝ) * q₂ := by exact_mod_cast Nat.lcm_le_mul (NeZero.pos q₁) (NeZero.pos q₂)
      _ ≤ N ^ (3 : ℕ) * N ^ (3 : ℕ) := mul_le_mul hq₁ hq₂ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hmax : max 1 ((Nat.lcm q₁ q₂ : ℝ) / M) ≤ N ^ (6 : ℕ) := max_le
    (one_le_pow₀ hN1) ((div_le_self (Nat.cast_nonneg _) hM).trans hL)
  have hheight : doubleRootHeight N M q₁ q₂ ≤ 10 * N ^ (7 : ℕ) := by
    unfold doubleRootHeight DITail.height
    simp only [one_mul]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hN1 DITail.omega_le_one).trans_eq (Real.rpow_one N))
      (by norm_num : (0 : ℝ) ≤ 10)) hmax (by positivity) (by positivity : 0 ≤ 10 * N)
    exact hh.trans_eq (by ring)
  have hH0 : 0 ≤ doubleRootHeight N M q₁ q₂ := (DITail.height_ge_two hN1).trans' (by norm_num)
  rw [finiteFrequencies_card]
  push_cast
  have hf := (Nat.floor_le hH0).trans hheight
  have hN7 : 1 ≤ N ^ (7 : ℕ) := one_le_pow₀ hN1
  have hN3 : (100 : ℝ) ≤ N ^ (3 : ℕ) := hbig.trans (le_self_pow₀ hN1 (by decide : 3 ≠ 0))
  have hm := mul_le_mul_of_nonneg_right hN3 (show 0 ≤ N ^ (7 : ℕ) by positivity)
  rw [← pow_add] at hm
  norm_num only [Nat.reduceAdd] at hm
  nlinarith only [hf, hm, hN7]

def rootSmallArgument (N M : ℝ) (q₁ q₂ : ℕ) (h : ℤ) : Prop :=
  |M / (Nat.lcm q₁ q₂ : ℝ) * (h : ℝ)| ≤ N ^ (2 * DITail.omega)

theorem productRootFrequency_high_argument_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 0 < M) (hMN : M ≤ N) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂]
    {h : ℤ} (hh : ¬rootSmallArgument N M q₁ q₂ h) :
    ‖productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h‖ ≤ N ^ (-198 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hL : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂)
  have hL1 : (1 : ℝ) ≤ Nat.lcm q₁ q₂ := by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂)
  have hpref : M / (Nat.lcm q₁ q₂ : ℝ) ≤ N := (div_le_self hM.le hL1).trans hMN
  have harg := cutoffFourier_high_argument_bound_M26 hN (show N ^ (2 * DITail.omega) ≤
      |M / (Nat.lcm q₁ q₂ : ℝ) * (h : ℝ)| by exact (lt_of_not_ge hh).le)
  unfold productRootFrequency doubleRootFrequency
  split_ifs
  · rw [norm_smul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (div_pos hM hL)]
    exact (mul_le_mul hpref harg (norm_nonneg _) hN0.le).trans_eq (by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0]
      norm_num)
  all_goals rw [norm_zero]; positivity

theorem productRootFrequency_small_window_error_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hq₁ : (q₁ : ℝ) ≤ N ^ (3 : ℕ)) (hq₂ : (q₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖(∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
        productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h) -
      (∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
        if rootSmallArgument N M q₁ q₂ h then productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h else 0)‖ ≤ N ^ (-188 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  rw [← sum_sub_distrib]
  have hb (h : ℤ) : ‖productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h -
      (if rootSmallArgument N M q₁ q₂ h then productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h else 0)‖ ≤ N ^ (-198 : ℝ) := by
    by_cases hh : rootSmallArgument N M q₁ q₂ h
    · rw [ite_eq_left hh, sub_self, norm_zero]; positivity
    · rw [ite_eq_right hh, sub_zero]
      exact productRootFrequency_high_argument_M26 hN (zero_lt_one.trans_le hM) hMN q₁ q₂ c₁ c₂ v₁ v₂ hh
  calc
    _ ≤ ∑ _h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0, N ^ (-198 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum fun h hh ↦ hb h)
    _ ≤ ((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).card : ℝ) * N ^ (-198 : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (by positivity)
    _ ≤ N ^ (10 : ℕ) * N ^ (-198 : ℝ) := mul_le_mul_of_nonneg_right
      (doubleRootFrequency_card_M26 hN hM q₁ q₂ hq₁ hq₂) (by positivity)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add (pos_of_M26_quarter_le hN)]; norm_num

end

end Erdos287.PairPrimeMoment
