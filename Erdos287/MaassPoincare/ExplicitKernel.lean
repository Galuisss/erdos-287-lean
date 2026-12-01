module

public import Erdos287.MaassPoincare.GeometricExpansion

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups

lemma scaledInversion_horocycle_re (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (scaledInversion c hc • horocyclePoint t y hy).re = -t / (c ^ 2 * (t ^ 2 + y ^ 2)) := by
  have hD : t ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg t, sq_pos_of_pos hy]
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [scaledInversion, horocyclePoint, Complex.div_re, Complex.normSq_apply]
  field_simp [hc, hD]

lemma scaledInversion_horocycle_im (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (scaledInversion c hc • horocyclePoint t y hy).im = y / (c ^ 2 * (t ^ 2 + y ^ 2)) := by
  have hD : t ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg t, sq_pos_of_pos hy]
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [scaledInversion, horocyclePoint, Complex.div_im, Complex.normSq_apply]
  field_simp [hc, hD]

/-- The universal actual matrix kernel is the explicit rational Fourier kernel used in the
Poincaré-to-Kloosterman calculation. -/
lemma geometricFourierKernel_explicit (n m : ℤ) (φ : ℝ → ℂ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    geometricFourierKernel n m φ c hc hy t =
      φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) *
        phase n (-t / (c ^ 2 * (t ^ 2 + y ^ 2))) * phase (-m) t := by
  unfold geometricFourierKernel seed
  rw [scaledInversion_horocycle_re, scaledInversion_horocycle_im]
  rfl

/-- The actual geometric kernel vanishes beyond the exact support-dependent modulus threshold. -/
lemma geometricFourierKernel_eq_zero_of_high (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) (hhigh : 1 < b * c ^ 2 * y) (t : ℝ) :
    geometricFourierKernel n m φ c hc hy t = 0 := by
  rw [geometricFourierKernel_explicit]
  have hzero : φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) = 0 := by
    by_contra hn
    have hh := hcut _ hn
    have hD : 0 < c ^ 2 * (t ^ 2 + y ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hc) (by nlinarith [sq_nonneg t, sq_pos_of_pos hy])
    have h := (le_div_iff₀ hD).1 hh
    have hbase : y < b * c ^ 2 * y ^ 2 := by nlinarith
    have hnonneg := mul_nonneg (mul_nonneg hb.le (sq_nonneg c)) (sq_nonneg t)
    nlinarith
  rw [hzero, zero_mul, zero_mul]

end Erdos287.MaassPoincare
