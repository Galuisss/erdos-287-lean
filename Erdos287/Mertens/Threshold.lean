import Erdos287.Mertens.Dimension
import Erdos287.Mertens.PreSievedProducts
import Erdos287.PreSieve

/-! The explicit Mertens dimension condition at the fixed tail threshold. -/

namespace Erdos287.Mertens

noncomputable section

open Real

attribute [local irreducible] sieveDimension M26

def smallSieveCutoff (N : ℝ) : ℕ := ⌊N ^ (1 / (10 : ℝ) ^ 18)⌋₊

theorem log_smallSieveCutoff_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 12 ≤ log (smallSieveCutoff N : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := two_pow_le_log_of_M26_quarter_le (e := 200)
    (by have := threshold_exponent_ge_1024; omega) hN
  let w : ℝ := N ^ (1 / (10 : ℝ) ^ 18)
  have hw0 : 0 < w := Real.rpow_pos_of_pos hN0 _
  have hwlog : 2 * (10 : ℝ) ^ 12 ≤ log w := by
    dsimp [w]
    rw [log_rpow hN0]
    have h := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18)
    norm_num at h ⊢
    linarith
  have hw2 : 2 ≤ w := by
    have h := log_le_sub_one_of_pos hw0
    linarith [show (1 : ℝ) ≤ 2 * 10 ^ 12 by norm_num]
  have hf1 : (1 : ℝ) ≤ ⌊w⌋₊ := by
    exact_mod_cast (Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ w))
  have hwf : w ≤ 2 * (⌊w⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one w
    linarith
  have hlog := log_le_log hw0 hwf
  rw [log_mul (by norm_num) (by linarith : (⌊w⌋₊ : ℝ) ≠ 0)] at hlog
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  change (10 : ℝ) ^ 12 ≤ log (⌊w⌋₊ : ℝ)
  linarith

theorem smallSieveCutoff_bounds_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 12 ≤ (smallSieveCutoff N : ℝ) ∧
      (10 : ℝ) ^ 12 ≤ log (smallSieveCutoff N : ℝ) := by
  have hl := log_smallSieveCutoff_M26 hN
  have hu0 : 0 < smallSieveCutoff N := by
    by_contra h
    have hz : smallSieveCutoff N = 0 := by omega
    simp only [hz, Nat.cast_zero, log_zero] at hl
    norm_num at hl
  exact ⟨hl.trans (log_le_self (by exact_mod_cast hu0.le)), hl⟩

theorem sieve_dimension_bound_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {u z : ℕ} (hu : smallSieveCutoff N ≤ u) (huz : u ≤ z) :
    (sieveIntervalProduct u z)⁻¹ ≤
      (log (z : ℝ) / log (u : ℝ)) * (1 + (1 / 100000000 : ℝ)) := by
  obtain ⟨hb, hbl⟩ := smallSieveCutoff_bounds_M26 hN
  have huR : (smallSieveCutoff N : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
  have hu16 : 16 ≤ u := by exact_mod_cast (show (16 : ℝ) ≤ u by linarith)
  have hl : (10 : ℝ) ^ 12 ≤ log (u : ℝ) := hbl.trans
    (log_le_log (by linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]) huR)
  have h1 : 160 / log (u : ℝ) ≤ 160 / (10 : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  have h2 : 16 / (u : ℝ) ≤ 16 / (10 : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hb.trans huR)
  have hbudget : 1 + 160 / log (u : ℝ) + 16 / (u : ℝ) ≤
      1 + (1 / 100000000 : ℝ) := by norm_num at h1 h2 ⊢; linarith
  exact (sieve_dimension_bound hu16 huz (by linarith)).trans
    (mul_le_mul_of_nonneg_left hbudget (by
      apply div_nonneg
      · exact (log_nonneg (by exact_mod_cast (show 1 ≤ z by omega)))
      · linarith))

theorem preSieveModulus_le_smallPrimeScale_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) ≤
      exp ((log N) ^ (1 / 3 : ℝ)) := by
  let W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus
  let B : ℝ := 10 ^ 100 * A.modulus * W * sieveDimension
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast preSieveModulus_pos _ _
  have hW0 : (0 : ℝ) < W := by linarith
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hbig : (1 : ℝ) ≤ 10 ^ 100 := by norm_num
  have hBW : (W : ℝ) ≤ B := by
    have hDk := mul_le_mul hD1 hk1 (by norm_num) (by positivity)
    have hc := mul_le_mul hbig hDk (by norm_num) (by positivity)
    have hp := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ W)
    dsimp [B]
    nlinarith
  have hB0 : 0 < B := hW0.trans_le hBW
  have hB1 : 0 ≤ log B := log_nonneg (hW1.trans hBW)
  have hv := one_le_log_of_M26_quarter_le hN
  have hlog2 : 0 ≤ log (2 + log N) := log_nonneg (by linarith)
  have hcoef : 1 ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  have hcommon := common_scale_bound hN
    (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD)
  change (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (log B + log (2 + log N)) ≤
    (log N) ^ (1 / 1000 : ℝ) at hcommon
  have hroot : log B ≤ (log N) ^ (1 / 1000 : ℝ) := by
    have hm := mul_nonneg (sub_nonneg.mpr hcoef) (add_nonneg hB1 hlog2)
    nlinarith
  have hlogW : log (W : ℝ) ≤ (log N) ^ (1 / 3 : ℝ) :=
    (log_le_log hW0 hBW).trans (hroot.trans
      (rpow_le_rpow_of_exponent_le hv (by norm_num)))
  have hexp := Real.exp_le_exp.mpr hlogW
  rwa [exp_log hW0] at hexp

theorem preSieve_primeFactors_le_smallPrimeCutoff_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {p : ℕ}
    (hp : p ∈ (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).primeFactors) :
    p ≤ ⌊exp ((log N) ^ (1 / 3 : ℝ))⌋₊ := by
  apply Nat.le_floor
  have hpW : p ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus :=
    Nat.le_of_dvd (preSieveModulus_pos _ _) (Nat.dvd_of_mem_primeFactors hp)
  exact (by exact_mod_cast hpW : (p : ℝ) ≤
    preSieveModulus (preSieveCutoff sieveDimension) A.modulus).trans
    (preSieveModulus_le_smallPrimeScale_M26 A hD hN)

end

end Erdos287.Mertens
