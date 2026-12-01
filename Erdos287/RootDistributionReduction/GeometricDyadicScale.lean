import Erdos287.RootDistributionReduction.GeometricLogBudget
import Erdos287.RootDistributionReduction.KloostermanScale
import Mathlib.Data.Nat.Log

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set
open scoped SchwartzMap FourierTransform ContDiff

attribute [local instance] lcmNeZero

def poissonBlockY (H B C : ℝ) : ℝ := 2 * C / (4 * Real.pi * Real.sqrt (H * B))

theorem poissonBlockY_window {H B C h b L : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hh : H ≤ h ∧ h ≤ 2 * H) (hb : B ≤ b ∧ b ≤ 2 * B)
    (hL : C ≤ L ∧ L ≤ 2 * C) :
    1 ≤ poissonBlockY H B C * (4 * Real.pi * Real.sqrt (h * b) / L) ∧
      poissonBlockY H B C * (4 * Real.pi * Real.sqrt (h * b) / L) ≤ 4 := by
  have hh0 : 0 < h := hH.trans_le hh.1
  have hb0 : 0 < b := hB.trans_le hb.1
  have hL0 : 0 < L := hC.trans_le hL.1
  have hroot0 : 0 < Real.sqrt (H * B) := Real.sqrt_pos.mpr (mul_pos hH hB)
  have hprod : H * B ≤ h * b := mul_le_mul hh.1 hb.1 hB.le hh0.le
  have hprod' : h * b ≤ (2 * H) * (2 * B) := mul_le_mul hh.2 hb.2 hb0.le (by positivity)
  have hroot : Real.sqrt (H * B) ≤ Real.sqrt (h * b) := Real.sqrt_le_sqrt hprod
  have hroot' : Real.sqrt (h * b) ≤ 2 * Real.sqrt (H * B) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ H * B)]
    nlinarith only [hprod']
  have hid : poissonBlockY H B C * (4 * Real.pi * Real.sqrt (h * b) / L) =
      (2 * C / L) * (Real.sqrt (h * b) / Real.sqrt (H * B)) := by
    unfold poissonBlockY
    field_simp
    <;> ring
  rw [hid]
  have hc : 1 ≤ 2 * C / L := (le_div_iff₀ hL0).mpr (by linarith [hL.2])
  have hc' : 2 * C / L ≤ 2 := (div_le_iff₀ hL0).mpr (by linarith [hL.1])
  have hr : 1 ≤ Real.sqrt (h * b) / Real.sqrt (H * B) := (le_div_iff₀ hroot0).mpr (by simpa using hroot)
  have hr' : Real.sqrt (h * b) / Real.sqrt (H * B) ≤ 2 := (div_le_iff₀ hroot0).mpr hroot'
  constructor
  · exact one_le_mul_of_one_le_of_one_le hc hr
  · exact (mul_le_mul hc' hr' (by positivity) (by norm_num)).trans_eq (by norm_num)

def poissonDyadicY (h b L : ℕ) : ℝ :=
  poissonBlockY ((2 : ℝ) ^ Nat.log 2 h) ((2 : ℝ) ^ Nat.log 2 b) ((2 : ℝ) ^ Nat.log 2 L)

theorem dyadic_positive_bounds {n : ℕ} (hn : n ≠ 0) :
    (2 : ℝ) ^ Nat.log 2 n ≤ n ∧ (n : ℝ) ≤ 2 * (2 : ℝ) ^ Nat.log 2 n := by
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hn
  · have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh.le

theorem poissonDyadicY_window {h b L : ℕ} (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0) :
    1 ≤ poissonDyadicY h b L * (4 * Real.pi * Real.sqrt ((h : ℝ) * b) / L) ∧
      poissonDyadicY h b L * (4 * Real.pi * Real.sqrt ((h : ℝ) * b) / L) ≤ 4 :=
  poissonBlockY_window (by positivity) (by positivity) (by positivity)
    (dyadic_positive_bounds hh) (dyadic_positive_bounds hb) (dyadic_positive_bounds hL)

theorem exp_three_le_twenty_seven : Real.exp (3 : ℝ) ≤ 27 := by
  have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 3
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh ⊢
  exact hh

theorem poissonDyadicY_large_of_small_argument {h b L : ℕ}
    (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0)
    (hx : 4 * Real.pi * Real.sqrt ((h : ℝ) * b) / L ≤ 1 / 1000000) :
    100 * Real.exp 3 ≤ poissonDyadicY h b L := by
  have hY0 : 0 ≤ poissonDyadicY h b L := by unfold poissonDyadicY poissonBlockY; positivity
  have hw := (poissonDyadicY_window hh hb hL).1
  have hm := mul_le_mul_of_nonneg_left hx hY0
  have hl : (1000000 : ℝ) ≤ poissonDyadicY h b L := by nlinarith only [hm, hw]
  have he := exp_three_le_twenty_seven
  linarith only [hl, he]

attribute [local irreducible] sieveDimension M26

theorem doubleRootHeight_trace_strong_budget_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ)) :
    doubleRootHeight N M q₁ q₂ / (Nat.lcm q₁ q₂ : ℝ) ≤ 1 / (100000000 : ℝ) ^ 2 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : 0 < M := (Real.rpow_pos_of_pos hN0 _).trans_le hM
  have hL0 : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂)
  have hMInv : M⁻¹ ≤ (N ^ (1 / 10 : ℝ))⁻¹ := (inv_le_inv₀ hM0 (by positivity)).mpr hM
  have hLInv : (Nat.lcm q₁ q₂ : ℝ)⁻¹ ≤ (N ^ (1 / 10 : ℝ))⁻¹ := (inv_le_inv₀ hL0 (by positivity)).mpr hL
  have hlog := log_scale_lower_M26 hN
  have hpower : (10 : ℝ) ^ 20 ≤ N ^ (1 / 100 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log N * (1 / 100 : ℝ))
    rw [← Real.rpow_def_of_pos hN0] at he
    linarith only [he, hlog]
  have hlarge : (10 : ℝ) ^ 20 ≤ N ^ (1 / 10 - DITail.omega) := hpower.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega]))
  calc
    _ ≤ 10 * N ^ DITail.omega * (M⁻¹ + (Nat.lcm q₁ q₂ : ℝ)⁻¹) := doubleRootHeight_div_lcm_le hN0 hM0 q₁ q₂
    _ ≤ 10 * N ^ DITail.omega * ((N ^ (1 / 10 : ℝ))⁻¹ + (N ^ (1 / 10 : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hMInv hLInv) (by positivity)
    _ = 20 / N ^ (1 / 10 - DITail.omega) := by rw [Real.rpow_sub hN0]; field_simp; ring
    _ ≤ 20 / (10 : ℝ) ^ 20 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlarge
    _ ≤ _ := by norm_num

theorem trace_argument_strong_of_height {L H : ℝ} (hL : 0 < L) {h b : ℤ}
    (hh : |(h : ℝ)| ≤ H) (hb : 0 ≤ b) (hbL : (b : ℝ) ≤ L)
    (hHL : H / L ≤ 1 / (100000000 : ℝ) ^ 2) :
    4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L ≤ 1 / 1000000 := by
  have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hH : 0 ≤ H := (abs_nonneg _).trans hh
  have hab : |((h : ℝ) * (b : ℝ))| ≤ H * L := by
    rw [abs_mul, abs_of_nonneg hbR]
    exact mul_le_mul hh hbL hbR hH
  have hheight : H * L ≤ (L / 100000000) ^ 2 := by
    have hh' := (div_le_iff₀ hL).mp hHL
    have hm := mul_le_mul_of_nonneg_right hh' hL.le
    nlinarith only [hm]
  have hsqrt : Real.sqrt |((h : ℝ) * (b : ℝ))| ≤ L / 100000000 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hab.trans hheight⟩
  apply (div_le_iff₀ hL).mpr
  have hm := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4 * Real.pi by positivity)
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ L / 100000000 by positivity)
  nlinarith only [hm, hp, hL]

end

end Erdos287.PairPrimeMoment
