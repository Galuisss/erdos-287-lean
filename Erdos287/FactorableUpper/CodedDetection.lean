import Erdos287.FactorableUpper.EncodingThreshold
import Erdos287.FactorableUpper.IntervalDetection

/-! Exact cyclic detection of the actual product and ordering conditions. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem logCode_mono (J : ℕ) {p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    logCode J p ≤ logCode J r := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hpr)) (Nat.cast_nonneg J)

theorem logCode_lt_iff_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hpN : (p : ℝ) ≤ N) (hrN : (r : ℝ) ≤ N) :
    logCode (codeScale N) p < logCode (codeScale N) r ↔ p < r := by
  constructor
  · intro h
    by_contra hpr
    exact (not_lt_of_ge (logCode_mono _ hr (by omega))) h
  · intro hpr
    have hN0 := pos_of_M26_quarter_le hN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hprR : (p : ℝ) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hpr
    have hg := logarithmic_half_gap hp0 hr0 hN0 (by linarith) (by linarith : (r : ℝ) ≤ 2 * N)
    have hmul := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (codeScale N))
    have hsep : 1 < (codeScale N : ℝ) * (1 / (4 * N)) := by
      simpa only [mul_one_div] using
        (show (1 : ℝ) < (codeScale N : ℝ) / (4 * N) by linarith [codeScale_separation_M26 hN])
    have hlo := (logCode_bounds (codeScale N) hr).1
    have hhi := (logCode_bounds (codeScale N) hp).2
    have hc : (logCode (codeScale N) p : ℝ) < logCode (codeScale N) r := by nlinarith
    exact_mod_cast hc

theorem product_interval_detection_M26 {ι : Type*} [Fintype ι] (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (hpN : ∀ i, (p i : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (ha : ∑ i, a i ≤ 10 ^ 18 + 2) :
    intervalCount (codeModulus N) 0 (codeThreshold N D + 1)
        (codeLinear (codeScale N) a p : ZMod (codeModulus N)) =
      if ((∏ i, p i ^ a i : ℕ) : ℝ) < D then 1 else 0 := by
  have hH := codeThreshold_no_wrap_M26 hN hD hDN
  have hc := codeLinear_no_wrap_M26 a p hp hN hpN ha
  rw [intervalCount_nat_le (by omega : codeThreshold N D < codeModulus N)
    (by omega : codeLinear (codeScale N) a p < codeModulus N)]
  congr 1
  exact propext (codeLinear_rosser_test_M26 a p hp hN hD hDN ha)

theorem order_interval_detection_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpN : (p : ℝ) ≤ N) (hrN : (r : ℝ) ≤ N) :
    intervalCount (codeModulus N) 1 (codeModulus N / 2)
        ((logCode (codeScale N) r : ZMod (codeModulus N)) -
          (logCode (codeScale N) p : ZMod (codeModulus N))) =
      if p < r then 1 else 0 := by
  have hmargin := codeLinear_no_wrap_M26 (fun _ : Bool => 1) (fun b => if b then p else r)
    (by intro b; cases b <;> simp [hp, hr]) hN
    (by intro b; cases b <;> simp [hpN, hrN]) (by simp)
  simp only [codeLinear, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul] at hmargin
  rw [intervalCount_difference (by omega)]
  congr 1
  exact propext (logCode_lt_iff_M26 hN hp hr hpN hrN)

end

end Erdos287.FactorableUpper
