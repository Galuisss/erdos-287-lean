module

public import Erdos287.MaassPoincare.StripEnergyDensity.Integrated
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity ContinuousMap
open scoped ContDiff ComplexConjugate

noncomputable section

/-- Parseval on the actual width-one horocycle, with its genuine height coefficients. -/
lemma hasSum_coefficient_sq {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => ‖coefficient F n y‖ ^ 2) (horizontalMass F y) := by
  let f := horocycleFunction hF hper hy
  have hsum := hasSum_sq_fourierCoeff (toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  dsimp only [f] at hsum
  simp_rw [fourierCoeff_toLp, fourierCoeff_horocycleFunction] at hsum
  have hm : (∫ t : AddCircle (1 : ℝ),
      ‖toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      horizontalMass F y := by
    rw [horizontalMass, horocycle_mass_eq_circle hF hper hy]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle f] with t ht
    rw [ht]
  rwa [hm] at hsum

/-- The true zero-mean horocycle Poincaré inequality, proved by Parseval and the exact Fourier
identity for horizontal differentiation. -/
theorem horizontalMass_le_derivative {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y)
    (hzero : heightFourierCoefficient F 0 y = 0) :
    horizontalMass F y ≤ horizontalMass (horizontalDerivative F) y := by
  have hFsum := hasSum_coefficient_sq hF hper hy
  have hDsum := hasSum_coefficient_sq hF.horizontalDerivative
    (horizontalDerivative_periodic hF hper) hy
  rw [← hFsum.tsum_eq, ← hDsum.tsum_eq]
  apply hFsum.summable.tsum_le_tsum _ hDsum.summable
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [coefficient_eq 0 hy, hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [coefficient_horizontalDerivative hF hper, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, mul_pow, mul_pow]
    have hn0 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hn
    have hpi : 1 ≤ (2 : ℝ) * |Real.pi| := by
      rw [abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hfactor : 1 ≤ ‖(n : ℂ)‖ ^ 2 * ((2 : ℝ) * |Real.pi|) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn0) (one_le_pow₀ hpi)
    nlinarith [sq_nonneg ‖coefficient F n y‖]

/-- On every high cusp region, zero-mode removal yields an explicit inverse-square energy tail.
The integrals are the actual horizontal masses, with no spectral cutoff. -/
theorem cusp_horizontal_tail_le {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b)
    (hzero : ∀ᵐ y ∂volume.restrict (Ici b), heightFourierCoefficient F 0 y = 0)
    (hD : IntegrableOn (horizontalMass (horizontalDerivative F)) (Ici b)) :
    (∫ y in Ici b, (1 / y ^ 2) * horizontalMass F y) ≤
      (1 / b ^ 2) * ∫ y in Ici b, horizontalMass (horizontalDerivative F) y := by
  have hbound : ∀ᵐ y ∂volume.restrict (Ici b),
      (1 / y ^ 2) * horizontalMass F y ≤
        (1 / b ^ 2) * horizontalMass (horizontalDerivative F) y := by
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ici] with y hy hyb
    have hypos := hb.trans_le hyb
    have hmass := horizontalMass_le_derivative hF hper hypos hy
    have hweight : 1 / y ^ 2 ≤ 1 / b ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hb)
      change b ≤ y at hyb
      nlinarith
    exact mul_le_mul hweight hmass (horizontalMass_nonneg F y) (by positivity)
  have hm : IntegrableOn (fun y => (1 / y ^ 2) * horizontalMass F y) (Ici b) := by
    apply (hD.const_mul (1 / b ^ 2)).mono'
      (((measurable_const.div (measurable_id.pow_const 2)).mul
        (horizontalMass_stronglyMeasurable hF.continuous).measurable).aestronglyMeasurable)
    filter_upwards [hbound] with y hy
    change ‖(1 / y ^ 2) * horizontalMass F y‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (horizontalMass_nonneg F y))]
  exact (integral_mono_ae hm (hD.const_mul _) hbound).trans_eq (integral_const_mul _ _)

end

end Erdos287.SpectralGap
