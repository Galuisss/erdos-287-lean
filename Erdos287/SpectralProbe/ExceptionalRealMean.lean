import Erdos287.SpectralProbe.ExceptionalMean

/-! Actual level averages over arbitrary real dyadic intervals. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def spectralLevelWindow (L : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊2 * L⌋₊).filter (fun N => L < (N : ℝ))

lemma spectralLevelWindow_pos {L : ℝ} {N : ℕ} (hN : N ∈ spectralLevelWindow L) : 0 < N :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1

lemma spectralLevelWindow_lower {L : ℝ} {N : ℕ} (hN : N ∈ spectralLevelWindow L) : L < (N : ℝ) :=
  (Finset.mem_filter.mp hN).2

lemma spectralLevelWindow_upper {L : ℝ} {N : ℕ} (hN : N ∈ spectralLevelWindow L) (hL : 0 ≤ L) : (N : ℝ) ≤ 2 * L :=
  le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).2) (Nat.floor_le (by positivity))

lemma spectralLevelWindow_card_le {L : ℝ} (hL : 0 ≤ L) : ((spectralLevelWindow L).card : ℝ) ≤ 2 * L := by
  have hc : (spectralLevelWindow L).card ≤ ⌊2 * L⌋₊ := by
    have hh := Finset.card_filter_le (Finset.Icc 1 ⌊2 * L⌋₊) (fun N : ℕ => L < (N : ℝ))
    simpa only [spectralLevelWindow, Nat.card_Icc, Nat.add_sub_cancel] using hh
  exact (by exact_mod_cast hc : ((spectralLevelWindow L).card : ℝ) ≤ ⌊2 * L⌋₊).trans (Nat.floor_le (by positivity))

def exceptionalRealMean (L U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ N : spectralLevelWindow L, exceptionalSurfaceMass (spectralLevelWindow_pos N.property) U Y I a hn0

lemma exceptionalRealMean_nonneg (L U : ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : 0 ≤ exceptionalRealMean L U Y I a hn0 := by
  exact Finset.sum_nonneg (fun _ _ => exceptionalSurfaceMass_nonneg _ U hY I a hn0)

lemma exceptionalRealMean_scale (L U : ℝ) {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalRealMean L U Z I a hn0 ≤
      (max 1 (Z / Y)) ^ (7 / 32 : ℝ) * exceptionalRealMean L U Y I a hn0 := by
  unfold exceptionalRealMean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun N hN => exceptionalSurfaceMass_scale _ U hY hZ I a hn0)

theorem exceptionalRealMean_fixed_bound {L : ℝ} (hL : 0 < L) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalRealMean L U Y I a hn0 ≤
      200000000 * (L + P) * (max 1 (Y * P / L)) ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let G := (max 1 (Y * P / L)) ^ (7 / 32 : ℝ)
  let A := ∑ n ∈ I, ‖a n‖ ^ 2
  have hG : 0 ≤ G := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hA : 0 ≤ A := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hterm (N : spectralLevelWindow L) : exceptionalSurfaceMass (spectralLevelWindow_pos N.property) U Y I a hn0 ≤
      100000000 * G * (1 + P / L) * A := by
    have hNL := (spectralLevelWindow_lower N.property).le
    have hratio := div_le_div_of_nonneg_left (mul_pos hY hP).le hL hNL
    have hratioP := div_le_div_of_nonneg_left hP.le hL hNL
    have hp := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left 1 (Y * P / N.val)))
      (max_le_max_left 1 hratio) (by norm_num : (0 : ℝ) ≤ 7 / 32)
    have hh := fixed_exceptional_surface_growth_bound (spectralLevelWindow_pos N.property) U hU I a hP hY hn0 hnP
    have hprod := mul_le_mul hp (add_le_add_left hratioP 1) (by positivity) hG
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 100000000)) hA
    apply hh.trans
    convert hm using 1 <;> ring
  calc
    _ ≤ ∑ N : spectralLevelWindow L, 100000000 * G * (1 + P / L) * A :=
      Finset.sum_le_sum (fun N _ => hterm N)
    _ = ((spectralLevelWindow L).card : ℝ) * (100000000 * G * (1 + P / L) * A) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (2 * L) * (100000000 * G * (1 + P / L) * A) :=
      mul_le_mul_of_nonneg_right (spectralLevelWindow_card_le hL.le) (by positivity)
    _ = _ := by
      dsimp only [G, A]
      field_simp [hL.ne']
      ring

end
end Erdos287.SpectralProbe
