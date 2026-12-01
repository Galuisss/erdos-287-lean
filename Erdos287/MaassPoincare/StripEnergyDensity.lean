module

public import Erdos287.MaassPoincare.StripEnergyDensity.Integrated

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace StripEnergyDensity

/-- The genuine hyperbolic strip form error: true `L²` mass plus intrinsic Dirichlet energy. -/
def stripFormError (F G : UpperHalfPlane → ℂ) : ℝ :=
  (∫ z in standardStrip, ‖F z - G z‖ ^ 2) +
    ∫ z in standardStrip, (dirichletDensity (F - G) (F - G) z).re

lemma coordinateDerivative_sub {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G) (z : UpperHalfPlane) :
    coordinateDerivative (F - G) z = coordinateDerivative F z - coordinateDerivative G z :=
  fderiv_sub ((hF z).differentiableAt (by simp)) ((hG z).differentiableAt (by simp))

lemma strip_square_mass_eq_horizontalMass {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    (∫ z in standardStrip, ‖F z‖ ^ 2) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * horizontalMass F y := by
  have hw : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  rw [(weighted_horizontalMass_integrable_and_integral hF hb hcut hw).2.2]
  apply setIntegral_congr_fun measurableSet_standardStrip
  intro z hz
  have hz0 : z.im ≠ 0 := ne_of_gt z.im_pos
  field_simp

lemma strip_dirichlet_eq_horizontalMass {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    (∫ z in standardStrip, (dirichletDensity F F z).re) =
      (∫ y in Ioi (0 : ℝ), horizontalMass (horizontalDerivative F) y) +
        ∫ y in Ioi (0 : ℝ), horizontalMass (verticalDerivative F) y := by
  have hx := weighted_horizontalMass_integrable_and_integral hF.horizontalDerivative.continuous hb
    (coordinateDerivative_heightSupport hcut 1) (continuous_const (y := (1 : ℝ))).continuousOn
  have hy := weighted_horizontalMass_integrable_and_integral hF.verticalDerivative.continuous hb
    (coordinateDerivative_heightSupport hcut Complex.I) (continuous_const (y := (1 : ℝ))).continuousOn
  simp only [mul_one, one_mul] at hx hy
  calc
    _ = ∫ z in standardStrip, z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2 +
        z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_standardStrip
      intro z hz
      change (dirichletDensity F F z).re =
        z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2 + z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2
      rw [dirichletDensity_self, Complex.ofReal_re]
      change z.im ^ 2 * (‖horizontalDerivative F z‖ ^ 2 + ‖verticalDerivative F z‖ ^ 2) = _
      ring
    _ = (∫ z in standardStrip, z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2) +
        ∫ z in standardStrip, z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2 := integral_add hx.2.1 hy.2.1
    _ = _ := congrArg₂ (· + ·) hx.2.2.symm hy.2.2.symm

/-- Actual finite Fourier truncations converge in the true strip `L²` plus Dirichlet form norm. -/
lemma stripFormError_partialSum_tendsto {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    Tendsto (fun I : Finset ℤ => stripFormError F (partialSum I F)) atTop (𝓝 0) := by
  have hw : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  have hmass := weighted_horizontal_error_mass_tendsto hF hper hb hcut hw (fun _ _ => by positivity)
  have hx := weighted_horizontal_error_mass_tendsto hF.horizontalDerivative
    (horizontalDerivative_periodic hF hper) hb (coordinateDerivative_heightSupport hcut 1)
    (continuous_const (y := (1 : ℝ))).continuousOn (fun _ _ => zero_le_one)
  have hy := weighted_horizontal_error_mass_tendsto hF.verticalDerivative
    (verticalDerivative_periodic hF hper) hb (coordinateDerivative_heightSupport hcut Complex.I)
    (continuous_const (y := (1 : ℝ))).continuousOn (fun _ _ => zero_le_one)
  simp only [one_mul] at hx hy
  have hall := hmass.add (hx.add hy)
  simp only [zero_add] at hall
  apply hall.congr'
  filter_upwards [] with I
  have hG := partialSum_coordinateSmooth hF hb hcut I
  have hH : CoordinateSmooth (F - partialSum I F) := fun z => (hF z).sub (hG z)
  have hHcut : ∀ z, (F - partialSum I F) z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
    intro z hz
    by_cases hFz : F z = 0
    · have hGz : partialSum I F z ≠ 0 := by simpa only [Pi.sub_apply, hFz, zero_sub, neg_ne_zero] using hz
      exact partialSum_heightSupport hcut I z hGz
    · exact hcut z hFz
  have hdX : horizontalDerivative (F - partialSum I F) =
      fun z => horizontalDerivative F z - partialSum I (horizontalDerivative F) z := by
    funext z
    change coordinateDerivative (F - partialSum I F) z 1 = _
    rw [coordinateDerivative_sub hF hG]
    change horizontalDerivative F z - horizontalDerivative (partialSum I F) z = _
    rw [horizontalDerivative_partialSum hF hper hb hcut]
  have hdY : verticalDerivative (F - partialSum I F) =
      fun z => verticalDerivative F z - partialSum I (verticalDerivative F) z := by
    funext z
    change coordinateDerivative (F - partialSum I F) z Complex.I = _
    rw [coordinateDerivative_sub hF hG]
    change verticalDerivative F z - verticalDerivative (partialSum I F) z = _
    rw [verticalDerivative_partialSum hF hb hcut]
  have hL : (∫ z in standardStrip, ‖F z - partialSum I F z‖ ^ 2) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * horizontalMass (fun z => F z - partialSum I F z) y :=
    strip_square_mass_eq_horizontalMass hH.continuous hb hHcut
  rw [stripFormError, hL, strip_dirichlet_eq_horizontalMass hH hb hHcut, hdX, hdY]

lemma partialSum_eq_seedCombination (I : Finset ℤ) (F : UpperHalfPlane → ℂ) :
    partialSum I F = PoincareBound.seedCombination I (fun _ => 1) (coefficient F) := by
  funext z
  simp only [partialSum, PoincareBound.seedCombination, one_mul, seed, phase]

end StripEnergyDensity

/-- Genuine finite integral Fourier modes with globally smooth coefficients approximate a smooth
periodic compact-height function in actual hyperbolic `L²` plus intrinsic Dirichlet energy.
Every coefficient keeps the original fixed height support. -/
theorem exists_smooth_finite_seed_strip_energy_approximation {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (φ : ℤ → ℝ → ℂ),
      (∀ n ∈ I, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) ∧
      StripEnergyDensity.stripFormError F (PoincareBound.seedCombination I (fun _ => 1) φ) < ε := by
  obtain ⟨I, hI⟩ := ((StripEnergyDensity.stripFormError_partialSum_tendsto hF hper hb hcut).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨I, StripEnergyDensity.coefficient F,
    fun n _ => StripEnergyDensity.coefficient_contDiff hF hb hcut n,
    fun n _ => StripEnergyDensity.coefficient_heightSupport hcut n, ?_⟩
  rwa [StripEnergyDensity.partialSum_eq_seedCombination] at hI

end

end Erdos287.MaassPoincare
