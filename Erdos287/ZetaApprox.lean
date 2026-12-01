import Erdos287.SmallConductor.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! An explicit pole approximation for the actual Riemann zeta function. -/

namespace Erdos287.ZetaApprox

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Asymptotics

def floorRemainder (t : ℝ) : ℂ := (⌊t⌋₊ : ℂ) - t

lemma floorRemainder_measurable : Measurable floorRemainder := by
  unfold floorRemainder
  fun_prop

lemma norm_floorRemainder (t : ℝ) (ht : 1 < t) : ‖floorRemainder t‖ ≤ 1 := by
  have hfloor := Nat.floor_le (show 0 ≤ t by linarith)
  have hfloor' := Nat.lt_floor_add_one t
  have heq : floorRemainder t = (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) := by
    simp [floorRemainder]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

def remainderIntegral (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), floorRemainder t * (t : ℂ) ^ (-(s + 1))

lemma norm_remainderIntegral {s : ℂ} (hs : 0 < s.re) :
    ‖remainderIntegral s‖ ≤ 1 / s.re :=
  SmallConductor.norm_integral_mul_cpow_le norm_floorRemainder hs

lemma zeta_integral_identity {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (remainderIntegral s + 1 / (s - 1)) := by
  have hO : (fun M : ℕ => ∑ _n ∈ Finset.Icc 1 M, ‖(1 : ℂ)‖) =O[atTop]
      (fun M : ℕ => (M : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_of_le _ (fun M => ?_)
    simp [Real.rpow_one]
  have hseries := LSeries_eq_mul_integral' (fun _ : ℕ => (1 : ℂ)) zero_le_one hs hO
  have hmain : 1 / (s - 1) = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs : (-s).re < -1) one_pos,
      ofReal_one, one_cpow, neg_add_eq_sub, ← neg_sub s, neg_div_neg_eq]
  have hint : IntegrableOn (fun t : ℝ => floorRemainder t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    SmallConductor.integrableOn_mul_cpow_of_bounded floorRemainder_measurable
      norm_floorRemainder (by linarith)
  have hmainint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs : (-s).re < -1) one_pos
  rw [← LSeries_one_eq_riemannZeta hs]
  change LSeries (fun _ : ℕ => (1 : ℂ)) s = _
  rw [hseries, remainderIntegral, hmain, ← integral_add hint hmainint]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 1 < t at ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith : t ≠ 0)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [floorRemainder, neg_add, cpow_add _ _ ht0, cpow_neg_one]
  field

theorem norm_zeta_sub_pole {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re := by
  have hs0 : s - 1 ≠ 0 := by
    apply ne_zero_of_re_pos
    simpa using hs
  have heq : riemannZeta s - 1 / (s - 1) = 1 + s * remainderIntegral s := by
    rw [zeta_integral_identity hs]
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖s * remainderIntegral s‖ := norm_add_le (1 : ℂ) (s * remainderIntegral s)
    _ ≤ 1 + ‖s‖ * (1 / s.re) := by
      rw [norm_one, norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (norm_remainderIntegral (s := s) (by linarith)) (norm_nonneg s))
    _ = _ := by ring

/-- The pole term has absolute error at most three in the low-frequency sieve disk. -/
theorem norm_zeta_one_add_sub_inv {z : ℂ} (hz : 0 < z.re) (hn : ‖z‖ ≤ 1 / 10) :
    ‖riemannZeta (1 + z) - 1 / z‖ ≤ 3 := by
  have hs : 1 < (1 + z).re := by simp only [add_re, one_re]; linarith
  have h := norm_zeta_sub_pole hs
  have hnorm : ‖(1 : ℂ) + z‖ ≤ 1 + 1 / 10 := by
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hRe : 1 ≤ (1 + z).re := hs.le
  have hdiv : ‖(1 : ℂ) + z‖ / (1 + z).re ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (1 + z).re)).mpr
    linarith
  simpa only [add_sub_cancel_left] using h.trans (show 1 + ‖(1 : ℂ) + z‖ / (1 + z).re ≤ 3 by linarith)

def regularZeta (z : ℂ) : ℂ := z * riemannZeta (1 + z)

theorem norm_regularZeta_sub_one {z : ℂ} (hz : 0 < z.re) (hn : ‖z‖ ≤ 1 / 10) :
    ‖regularZeta z - 1‖ ≤ 3 * ‖z‖ := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have heq : regularZeta z - 1 = z * (riemannZeta (1 + z) - 1 / z) := by
    unfold regularZeta
    field_simp
  rw [heq, norm_mul]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (norm_zeta_one_add_sub_inv hz hn) (norm_nonneg z)

private theorem ratio_near_one {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20)
    {A B C : ℂ} (hA : ‖A - 1‖ ≤ 6 * δ) (hB : ‖B - 1‖ ≤ 3 * δ)
    (hC : ‖C - 1‖ ≤ 3 * δ) : ‖A / (B * C) - 1‖ ≤ 50 * δ := by
  have hBn : ‖B‖ ≤ 1 + 3 * δ := by
    have h := norm_sub_le (B - 1) (-1 : ℂ)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h
    linarith
  have hBC : ‖B * C - 1‖ ≤ 7 * δ := by
    have heq : B * C - 1 = B * (C - 1) + (B - 1) := by ring
    rw [heq]
    have h := norm_add_le (B * (C - 1)) (B - 1)
    rw [norm_mul] at h
    have hp := mul_le_mul hBn hC (norm_nonneg _) (by linarith : 0 ≤ 1 + 3 * δ)
    nlinarith
  have hden : 1 / 2 ≤ ‖B * C‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (B * C)
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hden0 : B * C ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖B * C‖)
  have hnum : ‖A - B * C‖ ≤ 13 * δ := by
    have heq : A - B * C = (A - 1) - (B * C - 1) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have heq : A / (B * C) - 1 = (A - B * C) / (B * C) := by
    rw [sub_div, div_self hden0]
  rw [heq, norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖B * C‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden hδ]

/-- The full coordinate zeta model has the required relative pole approximation. -/
theorem norm_regularZeta_ratio_sub_one {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20) (hzn : ‖z‖ ≤ δ) (hwn : ‖w‖ ≤ δ) :
    ‖regularZeta (z + w) / (regularZeta z * regularZeta w) - 1‖ ≤ 50 * δ := by
  apply ratio_near_one hδ hδ'
  · have hsum : ‖z + w‖ ≤ 2 * δ := (norm_add_le _ _).trans (by linarith)
    have h := norm_regularZeta_sub_one
      (show 0 < (z + w).re by simp only [add_re]; linarith) (show ‖z + w‖ ≤ 1 / 10 by linarith)
    linarith
  · exact (norm_regularZeta_sub_one hz (by linarith)).trans (by linarith)
  · exact (norm_regularZeta_sub_one hw (by linarith)).trans (by linarith)

def coordinateZetaFactor (z w : ℂ) : ℂ :=
  riemannZeta (1 + (z + w)) / (riemannZeta (1 + z) * riemannZeta (1 + w))

def coordinatePoleFactor (z w : ℂ) : ℂ := z * w / (z + w)

lemma coordinate_relative_eq {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    coordinateZetaFactor z w / coordinatePoleFactor z w =
      regularZeta (z + w) / (regularZeta z * regularZeta w) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hw0 : w ≠ 0 := ne_zero_of_re_pos hw
  have hzw0 : z + w ≠ 0 := ne_zero_of_re_pos (by simp only [add_re]; linarith)
  have hzz := riemannZeta_ne_zero_of_one_lt_re
    (show 1 < (1 + z).re by simp only [add_re, one_re]; linarith)
  have hwz := riemannZeta_ne_zero_of_one_lt_re
    (show 1 < (1 + w).re by simp only [add_re, one_re]; linarith)
  unfold coordinateZetaFactor coordinatePoleFactor regularZeta
  field_simp [hz0, hw0, hzw0, hzz, hwz]

theorem coordinateZetaFactor_relative_error {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20) (hzn : ‖z‖ ≤ δ) (hwn : ‖w‖ ≤ δ) :
    ‖coordinateZetaFactor z w / coordinatePoleFactor z w - 1‖ ≤ 50 * δ := by
  rw [coordinate_relative_eq hz hw]
  exact norm_regularZeta_ratio_sub_one hz hw hδ hδ' hzn hwn

end

end Erdos287.ZetaApprox
