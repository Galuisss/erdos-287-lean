module

public import Erdos287.SpectralGap.CompactOrbitUnfolding
public import Erdos287.SpectralGap.HorizontalPartition

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff ComplexConjugate

noncomputable section

theorem integral_horizontalPeriodization {F : UpperHalfPlane → ℂ} (hF : Integrable F) :
    (∫ z in standardStrip, horizontalPeriodization F z) = ∫ z, F z := by
  have hmeas (h : effectiveInfinity 1) : AEStronglyMeasurable (fun z => F (h • z))
      (volume.restrict standardStrip) :=
    (hF.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul h volume)).restrict
  have he := (isFundamentalDomain_standardStrip 1).lintegral_eq_tsum'' (fun z => ‖F z‖ₑ)
  have hfinite : (∑' h : effectiveInfinity 1, ∫⁻ z in standardStrip, ‖F (h • z)‖ₑ) ≠ ⊤ := by
    rw [← he]
    exact hF.2.ne
  have hsum (z : UpperHalfPlane) : horizontalPeriodization F z =
      ∑' h : effectiveInfinity 1, F (h • z) := by
    have hh := (infinityIntegerEquiv 1).tsum_eq (fun h : effectiveInfinity 1 => F (h • z))
    change (∑' k : ℤ, F (infinityTranslation 1 k • z)) = _ at hh
    simpa only [horizontalPeriodization, infinityTranslation_smul] using hh
  simp_rw [hsum]
  rw [integral_tsum hmeas hfinite]
  exact ((isFundamentalDomain_standardStrip 1).integral_eq_tsum'' F hF).symm

def windowHeightSeed (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  horizontalPartition z * seed 0 φ z

lemma windowHeightSeed_coordinateSmooth {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    CoordinateSmooth (windowHeightSeed φ) :=
  fun z => (horizontalPartition_coordinateSmooth z).mul (seed_coordinate_contDiffAt 0 hφ z)

lemma windowHeightSeed_horizontalSupport (φ : ℝ → ℂ) (z : UpperHalfPlane)
    (hz : windowHeightSeed φ z ≠ 0) : |z.re| ≤ 2 :=
  horizontalPartition_support z (left_ne_zero_of_mul hz)

lemma windowHeightSeed_heightSupport {φ : ℝ → ℂ} {a A : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (z : UpperHalfPlane)
    (hz : windowHeightSeed φ z ≠ 0) : a ≤ z.im ∧ z.im ≤ A := by
  apply hcut z.im
  intro hφ0
  apply hz
  simp only [windowHeightSeed, seed, hφ0, zero_mul, mul_zero]

lemma horizontalPeriodization_windowHeightSeed (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    horizontalPeriodization (windowHeightSeed φ) z = seed 0 φ z := by
  unfold horizontalPeriodization windowHeightSeed
  simp_rw [seed_translate]
  rw [tsum_mul_right, horizontalPartition_sum, one_mul]

/-- The smooth finite-width partition exactly unfolds every compact-height periodic pairing. -/
theorem integral_windowHeightSeed_pairing {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {a A : ℝ} (ha : 0 < a) (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A)
    {G : UpperHalfPlane → ℂ} (hG : Continuous G)
    (hper : ∀ k : ℤ, ∀ z, G ((k : ℝ) +ᵥ z) = G z) :
    (∫ z, windowHeightSeed φ z * conj (G z)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient G 0 y)) := by
  have hc := hasCompactSupport_of_coordinateBox ha (windowHeightSeed_horizontalSupport φ)
    (windowHeightSeed_heightSupport hcut)
  have hI : Integrable (fun z => windowHeightSeed φ z * conj (G z)) :=
    ((windowHeightSeed_coordinateSmooth hφ).continuous.mul
      (Complex.continuous_conj.comp hG)).integrable_of_hasCompactSupport hc.mul_right
  rw [← integral_horizontalPeriodization hI]
  have he (z : UpperHalfPlane) :
      horizontalPeriodization (fun w => windowHeightSeed φ w * conj (G w)) z =
        seed 0 φ z * conj (G z) := by
    unfold horizontalPeriodization
    simp_rw [hper]
    rw [tsum_mul_right]
    rw [← horizontalPeriodization, horizontalPeriodization_windowHeightSeed]
  simp_rw [he]
  exact integral_seed_pairing_eq_height 0 hφ.continuous ha hcut hG

end

end Erdos287.SpectralGap
