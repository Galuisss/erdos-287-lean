/-
Floor-cutoff conversion adapted from lixiang90/chen_theorem,
commit 11dcca8fc3ab340358503278c46d72aef072a6e7.
Apache-2.0; see LICENSE and NOTICE in this directory.
-/
import Erdos287.LinearSieve.DensityRatio

namespace Erdos287.LinearSieve

noncomputable section

open Finset

/-- The floor changes a logarithmic cutoff by at most `log 2`. -/
theorem log_floor_cutoff_bounds (t : ℝ) (ht : 2 ≤ t) :
    0 < Real.log (⌊t⌋₊ : ℝ) ∧
      Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t ∧
      Real.log t ≤ Real.log (⌊t⌋₊ : ℝ) + Real.log 2 ∧
      Real.log t ≤ 2 * Real.log (⌊t⌋₊ : ℝ) := by
  have hn : 2 ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast ht)
  have hnR : (2 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < ⌊t⌋₊ := by linarith
  have hln := Real.log_pos (show (1 : ℝ) < ⌊t⌋₊ by linarith)
  have h2n : Real.log 2 ≤ Real.log (⌊t⌋₊ : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlnt := Real.log_le_log hn0 (Nat.floor_le (show 0 ≤ t by linarith))
  have ht2n : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one t
    linarith
  have hupper := Real.log_le_log (show 0 < t by linarith) ht2n
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hupper
  exact ⟨hln, hlnt, by linarith, by linarith⟩

theorem primeDensity_ratio_le_176 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    {w z : ℕ} (hw : 16 ≤ w) (hlog : 160 ≤ Real.log (w : ℝ)) (hwz : w ≤ z) :
    sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) ≤
      (1 + 176 / Real.log (w : ℝ)) * (Real.log (z : ℝ) / Real.log (w : ℝ)) := by
  have hlw : 0 < Real.log (w : ℝ) := by linarith
  have hlogw : Real.log (w : ℝ) ≤ (w : ℝ) := Real.log_le_self (Nat.cast_nonneg w)
  have hsmall : (16 : ℝ) / w ≤ 16 / Real.log (w : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hlw hlogw
  have hfactor : 1 + 160 / Real.log (w : ℝ) + 16 / (w : ℝ) ≤
      1 + 176 / Real.log (w : ℝ) := by
    calc
      _ ≤ 1 + 160 / Real.log (w : ℝ) + 16 / Real.log (w : ℝ) := add_le_add le_rfl hsmall
      _ = _ := by ring
  have hratio : 0 ≤ Real.log (z : ℝ) / Real.log (w : ℝ) := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))) hlw.le
  exact (primeDensity_sieveProduct_ratio_le_explicit P hP hodd hw hlog hwz).trans
    ((mul_le_mul_of_nonneg_left hfactor hratio).trans_eq (mul_comm _ _))

theorem primeDensity_real_ratio_le_explicit (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) (hlogfloor : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) :
    sieveProduct P primeDensity (⌊w⌋₊ + 1) / sieveProduct P primeDensity (⌊z⌋₊ + 1) ≤
      (1 + (6 * 176 + 2 * Real.log 2) / Real.log w) * (Real.log z / Real.log w) := by
  let K : ℝ := 176
  have hK : 0 < K := by norm_num [K]
  have hfloor16 : 16 ≤ ⌊w⌋₊ := by
    have hl := Real.log_le_self (Nat.cast_nonneg ⌊w⌋₊)
    exact_mod_cast (show (16 : ℝ) ≤ ⌊w⌋₊ by linarith)
  have hInteger : sieveProduct P primeDensity (⌊w⌋₊ + 1) / sieveProduct P primeDensity (⌊z⌋₊ + 1) ≤
      (1 + K / Real.log (⌊w⌋₊ : ℝ)) * (Real.log (⌊z⌋₊ : ℝ) / Real.log (⌊w⌋₊ : ℝ)) :=
    primeDensity_ratio_le_176 P hP hodd hfloor16 hlogfloor (Nat.floor_mono hwz)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hlm, hlmw, hwm, hw2m⟩ := log_floor_cutoff_bounds w hw
  obtain ⟨hln, hlnz, _, _⟩ := log_floor_cutoff_bounds z (hw.trans hwz)
  have hlw : 0 < Real.log w := hlm.trans_le hlmw
  have hlz : 0 < Real.log z := hln.trans_le hlnz
  have hl2w : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hKfloor : K / Real.log (⌊w⌋₊ : ℝ) ≤ 2 * K / Real.log w := by
    apply (div_le_div_iff₀ hlm hlw).mpr
    nlinarith
  have h2floor : Real.log 2 / Real.log (⌊w⌋₊ : ℝ) ≤
      2 * Real.log 2 / Real.log w := by
    apply (div_le_div_iff₀ hlm hlw).mpr
    nlinarith
  have hratio : Real.log w / Real.log (⌊w⌋₊ : ℝ) ≤
      1 + 2 * Real.log 2 / Real.log w := by
    calc
      _ ≤ (Real.log (⌊w⌋₊ : ℝ) + Real.log 2) / Real.log (⌊w⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right hwm hlm.le
      _ = 1 + Real.log 2 / Real.log (⌊w⌋₊ : ℝ) := by rw [add_div, div_self hlm.ne']
      _ ≤ _ := _root_.add_le_add le_rfl h2floor
  have hcross : 4 * K * Real.log 2 / (Real.log w * Real.log w) ≤ 4 * K / Real.log w := by
    apply (div_le_div_iff₀ (mul_pos hlw hlw) hlw).mpr
    nlinarith [mul_nonneg (show 0 ≤ 4 * K * Real.log w by positivity)
      (sub_nonneg.mpr hl2w)]
  have hfactor : (1 + 2 * K / Real.log w) * (1 + 2 * Real.log 2 / Real.log w) ≤
      1 + (6 * K + 2 * Real.log 2) / Real.log w := by
    calc
      _ = 1 + (2 * K + 2 * Real.log 2) / Real.log w +
          4 * K * Real.log 2 / (Real.log w * Real.log w) := by ring
      _ ≤ 1 + (2 * K + 2 * Real.log 2) / Real.log w + 4 * K / Real.log w :=
        _root_.add_le_add le_rfl hcross
      _ = _ := by ring
  calc
    _ ≤ (1 + K / Real.log (⌊w⌋₊ : ℝ)) *
        (Real.log (⌊z⌋₊ : ℝ) / Real.log (⌊w⌋₊ : ℝ)) :=
      hInteger
    _ ≤ (1 + 2 * K / Real.log w) * (Real.log z / Real.log (⌊w⌋₊ : ℝ)) := by
      gcongr
    _ = (Real.log z / Real.log w) *
        ((1 + 2 * K / Real.log w) * (Real.log w / Real.log (⌊w⌋₊ : ℝ))) := by
      field_simp
    _ ≤ (Real.log z / Real.log w) *
        ((1 + 2 * K / Real.log w) * (1 + 2 * Real.log 2 / Real.log w)) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos hlz hlw).le
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (Real.log z / Real.log w) * (1 + (6 * K + 2 * Real.log 2) / Real.log w) :=
      mul_le_mul_of_nonneg_left hfactor (div_pos hlz hlw).le
    _ = _ := by ring


theorem primeDensity_real_ratio_le_M26 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {w z : ℝ}
    (hw : (Mertens.smallSieveCutoff N : ℝ) ≤ w) (hwz : w ≤ z) :
    sieveProduct P primeDensity (⌊w⌋₊ + 1) / sieveProduct P primeDensity (⌊z⌋₊ + 1) ≤
      (1 + 2048 / Real.log w) * (Real.log z / Real.log w) := by
  obtain ⟨hcut, hcutlog⟩ := Mertens.smallSieveCutoff_bounds_M26 hN
  have hcut0 : (0 : ℝ) < Mertens.smallSieveCutoff N := by
    linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
  have hw2 : 2 ≤ w := by linarith [show (2 : ℝ) ≤ 10 ^ 12 by norm_num]
  have hfloor : Mertens.smallSieveCutoff N ≤ ⌊w⌋₊ := Nat.le_floor hw
  have hfloorR : (Mertens.smallSieveCutoff N : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlogfloor : 160 ≤ Real.log (⌊w⌋₊ : ℝ) := by
    have hl := Real.log_le_log hcut0 hfloorR
    linarith [show (160 : ℝ) ≤ 10 ^ 12 by norm_num]
  have hb := primeDensity_real_ratio_le_explicit P hP hodd hw2 hwz hlogfloor
  have hκ : 6 * 176 + 2 * Real.log 2 ≤ (2048 : ℝ) := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlw : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hfactor : 1 + (6 * 176 + 2 * Real.log 2) / Real.log w ≤ 1 + 2048 / Real.log w :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hκ hlw)
  exact hb.trans (mul_le_mul_of_nonneg_right hfactor
    (div_nonneg (Real.log_nonneg (by linarith)) hlw))

end

end Erdos287.LinearSieve
