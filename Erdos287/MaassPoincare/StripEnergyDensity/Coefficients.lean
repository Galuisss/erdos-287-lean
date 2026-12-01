module

public import Erdos287.MaassPoincare.FourierODE
public import Erdos287.MaassPoincare.StripFourierDensity

@[expose] public section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

/-- Actual horocycle Fourier coefficients, extended by zero below the upper half-plane. -/
def coefficient (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  if 0 < y then heightFourierCoefficient F n y else 0

lemma coefficient_eq {F : UpperHalfPlane → ℂ} (n : ℤ) {y : ℝ} (hy : 0 < y) :
    coefficient F n y = heightFourierCoefficient F n y := ite_eq_left hy

lemma heightFourierCoefficient_eq_zero_of_heightSupport {F : UpperHalfPlane → ℂ}
    {b B y : ℝ} (hy : 0 < y)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (hout : y < b ∨ B < y) (n : ℤ) :
    heightFourierCoefficient F n y = 0 := by
  have he : (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = 0 := by
    funext x
    have hF0 : F (UpperHalfPlane.ofComplex ⟨x, y⟩) = 0 := by
      by_contra hn
      have hh := hcut _ hn
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy] at hh
      change b ≤ y ∧ y ≤ B at hh
      rcases hout with hout | hout
      · exact (not_le_of_gt hout) hh.1
      · exact (not_le_of_gt hout) hh.2
    simp only [hF0, zero_mul, Pi.zero_apply]
  change (∫ x in (0 : ℝ)..1, F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = 0
  rw [he]
  exact intervalIntegral.integral_zero

lemma coefficient_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (n : ℤ) :
    ∀ y, coefficient F n y ≠ 0 → b ≤ y ∧ y ≤ B := by
  intro y hy
  have hypos : 0 < y := by
    by_contra hn
    exact hy (ite_eq_right hn)
  by_contra hh
  apply hy
  rw [coefficient_eq n hypos]
  apply heightFourierCoefficient_eq_zero_of_heightSupport hypos hcut _ n
  exact not_and_or.mp hh |>.imp lt_of_not_ge lt_of_not_ge

lemma coefficient_zero_germ {F : UpperHalfPlane → ℂ} {b B y : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (hy : y ≤ 0) (n : ℤ) :
    coefficient F n =ᶠ[𝓝 y] 0 := by
  filter_upwards [isOpen_Iio.mem_nhds (hy.trans_lt hb)] with t ht
  change coefficient F n t = 0
  by_contra hn
  exact (not_le_of_gt ht) (coefficient_heightSupport hcut n t hn).1

/-- Compact-positive-height smooth functions give globally smooth genuine height coefficients,
with exactly the original fixed height support. -/
lemma coefficient_contDiff {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (n : ℤ) :
    ContDiff ℝ ∞ (coefficient F n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : 0 < y
  · apply ((heightFourierCoefficient_contDiffOn hF n).contDiffAt (isOpen_Ioi.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact coefficient_eq n ht
  · exact contDiffAt_const.congr_of_eventuallyEq (coefficient_zero_germ hb hcut (le_of_not_gt hy) n)

lemma coefficient_hasDerivAt {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (n : ℤ) (y : ℝ) :
    HasDerivAt (coefficient F n) (coefficient (verticalDerivative F) n y) y := by
  by_cases hy : 0 < y
  · rw [coefficient_eq n hy]
    apply (heightFourierCoefficient_hasDerivAt hF n hy).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact coefficient_eq n ht
  · have he := coefficient_zero_germ hb hcut (le_of_not_gt hy) n
    rw [show coefficient (verticalDerivative F) n y = 0 from ite_eq_right hy]
    exact (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq he

lemma coefficient_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (n : ℤ) :
    deriv (coefficient F n) = coefficient (verticalDerivative F) n :=
  funext (fun y => (coefficient_hasDerivAt hF hb hcut n y).deriv)

/-- Horizontal differentiation of the actual coefficient, including the zero frequency. -/
lemma coefficient_horizontalDerivative {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (n : ℤ) (y : ℝ) :
    coefficient (horizontalDerivative F) n y =
      ((n : ℂ) * (2 * Real.pi * Complex.I)) * coefficient F n y := by
  by_cases hy : 0 < y
  · rw [coefficient_eq n hy, coefficient_eq n hy]
    have he : UpperHalfPlane.ofComplex (⟨1, y⟩ : ℂ) =
        (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex (⟨0, y⟩ : ℂ) := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨1, y⟩ : ℂ)) hy,
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨0, y⟩ : ℂ)) hy]
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd]
    have hboundary : F (UpperHalfPlane.ofComplex ⟨1, y⟩) = F (UpperHalfPlane.ofComplex ⟨0, y⟩) := by
      rw [he]
      simpa only [Int.cast_one] using hper 1 (UpperHalfPlane.ofComplex ⟨0, y⟩)
    have hh := integral_deriv_mul_phase (hF.horizontal y hy) hboundary (-n)
    change (∫ x in (0 : ℝ)..1, horizontalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = _
    simp_rw [horizontalDerivative_eq_deriv hF _ _ hy]
    rw [hh]
    simp only [Int.cast_neg, neg_mul, neg_neg]
    rfl
  · simp only [coefficient, hy, ↓reduceIte, mul_zero]

end

end Erdos287.MaassPoincare.StripEnergyDensity
