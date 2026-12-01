import Erdos287.ClassicalDI.Bessel.KLower
import Erdos287.SpectralProbe.Bessel

namespace Erdos287.ClassicalDI.Bessel

noncomputable section
open MeasureTheory Set Erdos287.SpectralProbe

theorem besselAverage_lower {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) : u ^ (-r) / 250 ≤ besselAverage r u := by
  have hmass : (∫ s in Ioi (0 : ℝ), probeR (s / u) * (u ^ (-r) / 250) / s) = u ^ (-r) / 250 := by
    have heq (s : ℝ) : probeR (s / u) * (u ^ (-r) / 250) / s =
        (u ^ (-r) / 250) * (probeR (s / u) / s) := by ring
    simp_rw [heq]
    rw [integral_const_mul, scaledProbe_mass hu, mul_one]
  rw [← hmass]
  apply integral_mono_ae (integrable_probe_times hu continuousOn_const) (integrable_besselAverage r hu)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases hz : probeR (s / u) = 0
  · simp only [hz, zero_mul, zero_div, le_refl]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (K_lower_bound hr hr' hu hu'
        (probeR_scaled_support hu hz)) (probeR_nonneg _)) hs.le

theorem weighted_besselAverage_lower {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (max (1 : ℝ) ((N : ℝ) / P)) ^ r / 250 ≤ besselAverage r (probeHeight N P) := by
  let u := probeHeight N P
  have hu : 0 < u := probeHeight_pos hN hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu1 : u ≤ 1 := (probeHeight_le N P).trans (by norm_num)
  have hone : (1 : ℝ) ≤ u⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu).mpr (by simpa using hu1)
  have hprod := mul_le_mul_of_nonneg_left (min_le_right (1 / 100 : ℝ) (P / N))
    (div_pos hN0 hP).le
  have hcancel : ((N : ℝ) / P) * (P / N) = 1 := by field_simp
  rw [hcancel] at hprod
  have hratio : (N : ℝ) / P ≤ u⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu).mpr hprod
  have hpow := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left (1 : ℝ) ((N : ℝ) / P)))
    (max_le hone hratio) hr
  rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hpow
  exact (div_le_div_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 250)).trans
    (besselAverage_lower hr hr' hu (probeHeight_le N P))

theorem besselAverage_pos {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) : 0 < besselAverage r (probeHeight N P) :=
  (div_pos (Real.rpow_pos_of_pos (probeHeight_pos hN hP) _) (by norm_num)).trans_le
    (besselAverage_lower hr hr' (probeHeight_pos hN hP) (probeHeight_le N P))

theorem weighted_besselAverage_square {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r) ≤ 62500 * besselAverage r (probeHeight N P) ^ 2 := by
  have h := weighted_besselAverage_lower hN hP hr hr'
  have hm : (max (1 : ℝ) ((N : ℝ) / P)) ^ r ≤ 250 * besselAverage r (probeHeight N P) :=
    by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 250)).mp h
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hm 2
  have heq : (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r) =
      ((max (1 : ℝ) ((N : ℝ) / P)) ^ r) ^ 2 := by
    rw [← Real.rpow_mul_natCast (le_trans zero_le_one (le_max_left _ _))]
    congr 1
    push_cast
    ring
  rw [heq]
  nlinarith only [hs]


end
end Erdos287.ClassicalDI.Bessel
