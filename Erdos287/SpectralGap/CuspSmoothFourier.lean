module

public import Erdos287.SpectralGap.CuspTestForm
public import Erdos287.SpectralGap.PositiveHeightSecondGreen

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff ComplexConjugate

noncomputable section

lemma periodic_heightFourierCoefficient_horizontalSecond {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (horizontalSecond F) n y =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * heightFourierCoefficient F n y := by
  have hp (x : ℝ) : F (UpperHalfPlane.ofComplex (⟨x + 1, y⟩ : ℂ)) =
      F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) := by
    have hh := hper 1 (horocyclePoint x y hy)
    rw [← horocyclePoint_add_int] at hh
    simpa only [horocyclePoint, Int.cast_one, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x + 1, y⟩ : ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy] using hh
  have hh := integral_second_mul_phase (hF.horizontal y hy) hp (-n)
  unfold heightFourierCoefficient
  convert hh using 1
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  · simp only [Int.cast_neg, mul_neg, neg_sq]

/-- The actual Fourier Laplacian identity in every genuine smooth periodic cusp coordinate. -/
lemma periodic_heightFourierCoefficient_laplacian {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (hyperbolicLaplacian F) n y =
      (y ^ 2 : ℝ) • ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) •
        heightFourierCoefficient F n y) - iteratedDeriv 2 (heightFourierCoefficient F n) y) := by
  have hiH := (horizontalSecond_integrand_continuous hF n hy).intervalIntegrable (μ := volume) 0 1
  have hiV := (heightFourierIntegrand_continuous hF.verticalSecond_continuous n hy).intervalIntegrable (μ := volume) 0 1
  have he (x : ℝ) : hyperbolicLaplacian F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x =
      (-(y ^ 2) : ℝ) • (horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x +
        verticalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    rw [hyperbolicLaplacian, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    change (-(y ^ 2) : ℝ) • (_ + _) * phase (-n) x = (-(y ^ 2) : ℝ) • (_ + _)
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  change (∫ x in (0 : ℝ)..1, hyperbolicLaplacian F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = _
  simp_rw [he]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_add hiH hiV]
  change (-(y ^ 2) : ℝ) • (heightFourierCoefficient (horizontalSecond F) n y +
    heightFourierCoefficient (verticalSecond F) n y) = _
  rw [periodic_heightFourierCoefficient_horizontalSecond hF hper n hy,
    ← heightFourierCoefficient_secondDeriv hF n hy]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring

lemma modularCuspChart_laplacian {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    hyperbolicLaplacian (modularCuspChart hN F g) z =
      hyperbolicLaplacian F.val (g • (widthDilation hN • z)) := by
  have hG := F.property.2.1.mobius g
  have hd := hyperbolicLaplacian_realMobius (f := fun w => F.val (g • w)) (widthDilation hN) z
    ((hG (widthDilation hN • z)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  have hg := hyperbolicLaplacian_mobius g (widthDilation hN • z)
    ((F.property.2.1 _).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  exact hd.trans hg

/-- Zero-frequency second-order Green identity in any actual periodic cusp coordinate. -/
theorem periodic_zeroMode_height_green {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient F 0 y))) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (hyperbolicLaplacian F) 0 y)) := by
  have hl (y : ℝ) (hy : 0 < y) : (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient F 0 y)) =
      -(iteratedDeriv 2 φ y * conj (heightFourierCoefficient F 0 y)) := by
    simp only [laplacianHeight, Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_smul, zero_sub, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  have hr (y : ℝ) (hy : 0 < y) : (1 / y ^ 2 : ℝ) •
      (φ y * conj (heightFourierCoefficient (hyperbolicLaplacian F) 0 y)) =
      -(φ y * conj (iteratedDeriv 2 (heightFourierCoefficient F 0) y)) := by
    rw [periodic_heightFourierCoefficient_laplacian hF hper 0 hy]
    simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_smul, zero_sub,
      Complex.real_smul, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_neg, integral_neg]
  congr 1
  rw [setIntegral_Ioi_eq_integral_of_height_support hb (fun y hy =>
      secondDeriv_support_height_interval φ hcut (left_ne_zero_of_mul hy)),
    setIntegral_Ioi_eq_integral_of_height_support hb (fun y hy => hcut y (left_ne_zero_of_mul hy))]
  exact integral_second_mul_conj_eq_mul_second_of_positive hφ
    (fun y hy => (heightFourierCoefficient_contDiffOn hF 0).contDiffAt (isOpen_Ioi.mem_nhds hy)) hb hcut

end

end Erdos287.SpectralGap
