import Erdos287.AffineDivisorMean.CommonBudget

/-! The common start supplies the progression density used in the actual B5 columns. -/

namespace Erdos287.AffineDivisorMean

attribute [local irreducible] sieveDimension M26

noncomputable def b5Alpha : ℝ := 1 / 400000000000
noncomputable def b5Tau : ℝ := 1 / 20000000000

theorem log_ge_one_e24_of_quarter {x : ℝ} (hx : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (1000000000000000000000000 : ℝ) ≤ Real.log x := by
  have hh := two_pow_le_log_of_M26_quarter_le (e := 80)
    (by have := threshold_exponent_ge_1024; omega) hx
  exact (show (1000000000000000000000000 : ℝ) ≤ 2 ^ 80 by norm_num).trans hh

theorem b5_density_gap {x : ℝ} (hx : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    x ^ (3 * b5Alpha) + 1 ≤ x ^ b5Tau / 1024 := by
  have hxpos := pos_of_M26_quarter_le hx
  have hlog := log_ge_one_e24_of_quarter hx
  have hx1 : 1 ≤ x := by
    have hh := Real.one_le_exp (by linarith : 0 ≤ Real.log x)
    simpa only [Real.exp_log hxpos] using hh
  have hlog2048 : Real.log (2048 : ℝ) ≤ 2047 := by
    simpa only [show (2048 : ℝ) - 1 = 2047 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2048)
  have hratio : (2048 : ℝ) ≤ x ^ (b5Tau - 3 * b5Alpha) := by
    apply Real.le_rpow_of_log_le hxpos
    dsimp [b5Tau, b5Alpha]
    nlinarith only [hlog, hlog2048]
  have hprod : 2048 * x ^ (3 * b5Alpha) ≤ x ^ b5Tau := by
    calc
      _ ≤ x ^ (b5Tau - 3 * b5Alpha) * x ^ (3 * b5Alpha) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hsmall : 1 ≤ x ^ (3 * b5Alpha) := Real.one_le_rpow hx1 (by norm_num [b5Alpha])
  nlinarith only [hprod, hsmall]

theorem cast_div_ge_of_margin (Z s : ℕ) (hs : 0 < s) {A : ℝ}
    (h : A + 1 ≤ (Z : ℝ) / s) : A ≤ ((Z / s : ℕ) : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have heq : ((Z % s : ℕ) : ℝ) + (s : ℝ) * ((Z / s : ℕ) : ℝ) = Z := by exact_mod_cast Nat.mod_add_div Z s
  have hrem : ((Z % s : ℕ) : ℝ) < s := by exact_mod_cast Nat.mod_lt Z hs
  have hh : (Z : ℝ) / s < ((Z / s : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hsR).mpr
    nlinarith only [heq, hrem]
  linarith only [h, hh]

theorem b5_column_density (N Y s : ℕ) (hs : 0 < s) {x X S V : ℝ}
    (hx : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hX : 0 ≤ X) (hXupper : X ≤ x ^ 3)
    (_hS : 0 < S) (hsupper : (s : ℝ) ≤ 8 * S)
    (hVS : x ^ b5Tau / 16 ≤ V / S) (hend : V / 8 ≤ ((N + Y : ℕ) : ℝ)) :
    X ^ b5Alpha ≤ (((N + Y) / s : ℕ) : ℝ) := by
  have hxpos := pos_of_M26_quarter_le hx
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hXpow : X ^ b5Alpha ≤ x ^ (3 * b5Alpha) := by
    have hh := Real.rpow_le_rpow hX hXupper (by norm_num [b5Alpha] : (0 : ℝ) ≤ b5Alpha)
    simpa only [← Real.rpow_natCast_mul hxpos.le, Nat.cast_ofNat] using hh
  have hratio : x ^ b5Tau / 1024 ≤ (V / 8) / (8 * S) := by
    have hh := div_le_div_of_nonneg_right hVS (by norm_num : (0 : ℝ) ≤ 64)
    convert hh using 1 <;> ring
  have hinterval : (V / 8) / (8 * S) ≤ ((N + Y : ℕ) : ℝ) / s :=
    div_le_div₀ (Nat.cast_nonneg _) hend hsR hsupper
  apply cast_div_ge_of_margin (N + Y) s hs
  exact (add_le_add hXpow le_rfl).trans ((b5_density_gap hx).trans (hratio.trans hinterval))

theorem b5_column_start (N s : ℕ) {x S V : ℝ}
    (hx : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hS : 0 < S) (hsupper : (s : ℝ) ≤ 8 * S)
    (hVS : x ^ b5Tau / 16 ≤ V / S) (hstart : V / 8 ≤ ((N + 1 : ℕ) : ℝ)) : s ≤ N + 1 := by
  have hgap := b5_density_gap hx
  have hpow : 0 ≤ x ^ (3 * b5Alpha) := Real.rpow_nonneg (pos_of_M26_quarter_le hx).le _
  have hxlarge : (1024 : ℝ) ≤ x ^ b5Tau := by linarith only [hgap, hpow]
  have hVS' := (le_div_iff₀ hS).mp hVS
  have hh := mul_le_mul_of_nonneg_right hxlarge hS.le
  have hVlarge : 64 * S ≤ V := by nlinarith only [hVS', hh]
  have hfinal : (s : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := hsupper.trans ((by linarith only [hVlarge] : 8 * S ≤ V / 8).trans hstart)
  exact_mod_cast hfinal

theorem b5_groupingOrder_le_dimension : ProgressionDivisors.groupingOrder b5Alpha ≤ sieveDimension := by
  have hm : ProgressionDivisors.groupingOrder b5Alpha = 1600000000001 := by
    norm_num [ProgressionDivisors.groupingOrder, b5Alpha]
  have hpow : (2 : ℕ) ^ 41 ≤ 2 ^ 16000000 := pow_le_pow_right₀ (by norm_num) (by norm_num : 41 ≤ 16000000)
  have hbound : (2 : ℕ) ^ 16000000 ≤ sieveDimension := by
    unfold sieveDimension
    exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num : 1 ≤ 26)
  rw [hm]
  exact (show 1600000000001 ≤ (2 : ℕ) ^ 41 by norm_num).trans (hpow.trans hbound)

end Erdos287.AffineDivisorMean
