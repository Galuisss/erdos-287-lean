module

public import Erdos287.SpectralGap.SurfaceCoefficientBudgets

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity SpectralGap
open scoped ContDiff

noncomputable section

/-- The horizontal derivative of each genuine height Fourier coefficient has a uniform local `L²`
budget from the actual surface Dirichlet energy. -/
theorem smooth_fourier_height_horizontal_derivative_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (n : ℤ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in b..B, ‖heightFourierCoefficient (horizontalDerivative F.val) n y‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hEh := energy_integrable_highStrip hN F hE hb
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖horizontalDerivative F.val z‖ ^ 2) (highStrip b) := by
    apply hEh.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (F.property.2.1.horizontalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hAc : IntegrableOn (fun z => z.im ^ 2 * (1 : ℝ) * ‖horizontalDerivative F.val z‖ ^ 2)
      (highStrip b) := by simpa only [mul_one] using hA
  have hD := weighted_highStrip_integral (F := horizontalDerivative F.val) (w := fun _ => 1) hb hAc
  simp only [one_mul, mul_one] at hD
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient (horizontalDerivative F.val) n y‖ ^ 2)
      (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1.horizontalDerivative n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
  have hlocal := setIntegral_mono_on hci
    (hD.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)) measurableSet_Icc
    (fun y hy => smooth_coefficient_sq_le_horizontalMass F.property.2.1.horizontalDerivative
      (horizontalDerivative_periodic F.property.2.1 (smooth_horizontal_periodic F)) n (hb.trans_le hy.1))
  have hsub : (∫ y in Icc b B, horizontalMass (horizontalDerivative F.val) y) ≤
      ∫ y in Ici b, horizontalMass (horizontalDerivative F.val) y := setIntegral_mono_set hD.1
    (Filter.Eventually.of_forall (fun y => horizontalMass_nonneg _ y))
    (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))
  have hDE : (∫ y in Ici b, horizontalMass (horizontalDerivative F.val) y) ≤
      ∫ z in highStrip b, PeriodizationEnergy.energy F.val z := by
    rw [hD.2]
    apply integral_mono hA hEh
    intro z
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  exact hlocal.trans (hsub.trans (hDE.trans (smooth_energy_highStrip_bound hN F hE hb)))


lemma smooth_nonzero_coefficient_le_horizontal_derivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    ‖heightFourierCoefficient F n y‖ ^ 2 ≤
      ‖heightFourierCoefficient (horizontalDerivative F) n y‖ ^ 2 := by
  have he := coefficient_horizontalDerivative hF hper n y
  rw [coefficient_eq n hy, coefficient_eq n hy] at he
  rw [he, norm_mul, mul_pow]
  have hn0 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn
  have hpi : 1 ≤ (2 : ℝ) * |Real.pi| := by
    rw [abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hfactor : 1 ≤ ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn0)
      (one_le_pow₀ hpi)
  exact le_mul_of_one_le_left (sq_nonneg _) hfactor

/-- Every nonzero original Fourier mode has a local square-mass bound from genuine surface
Dirichlet energy alone. -/
theorem smooth_nonzero_fourier_height_energy_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {n : ℤ} (hn : n ≠ 0) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in Icc b B, ‖heightFourierCoefficient F.val n y‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient F.val n y‖ ^ 2) (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1 n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  have hdi : IntegrableOn (fun y => ‖heightFourierCoefficient (horizontalDerivative F.val) n y‖ ^ 2) (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1.horizontalDerivative n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  have hlocal := setIntegral_mono_on hci hdi measurableSet_Icc
    (fun y hy => smooth_nonzero_coefficient_le_horizontal_derivative F.property.2.1
      (smooth_horizontal_periodic F) hn (hb.trans_le hy.1))
  have hd := smooth_fourier_height_horizontal_derivative_mass_bound hN F hE n hb hbB
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc] at hd
  exact hlocal.trans hd

end

end Erdos287.TauCetiPort.Smooth
