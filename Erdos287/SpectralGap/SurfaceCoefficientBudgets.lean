module

public import Erdos287.SpectralGap.SurfaceCuspTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

lemma smooth_coefficient_sq_le_horizontalMass {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ‖heightFourierCoefficient F n y‖ ^ 2 ≤ horizontalMass F y := by
  have hs := hasSum_coefficient_sq hF hper hy
  have hh := hs.summable.le_tsum n (fun _ _ => sq_nonneg _)
  simpa only [hs.tsum_eq, coefficient_eq n hy] using hh

lemma heightCoefficient_interval_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (n : ℤ) {b B : ℝ} (hb : 0 < b) :
    ContinuousOn (heightFourierCoefficient F n) (Icc b B) :=
  (heightFourierCoefficient_contDiffOn hF n).continuousOn.mono
    (fun _ hy => hb.trans_le hy.1)

/-- The actual height Fourier coefficients have a uniform local `L²` budget obtained from true
surface mass and the proved cusp packing. -/
theorem smooth_fourier_height_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (n : ℤ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in b..B, ‖heightFourierCoefficient F.val n y‖ ^ 2) ≤
      B ^ 2 * (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hmass := smooth_square_mass_integrable_highStrip hN F hb
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖F.val z‖ ^ 2 = ‖F.val z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hMc : IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F.val z‖ ^ 2)
      (highStrip b) := by simp_rw [hcancel]; exact hmass
  have hM := weighted_highStrip_integral (F := F.val) (w := fun y => 1 / y ^ 2) hb hMc
  simp_rw [hcancel] at hM
  have hmi := hM.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient F.val n y‖ ^ 2) (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1 n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  have hpoint (y : ℝ) (hy : y ∈ Icc b B) :
      ‖heightFourierCoefficient F.val n y‖ ^ 2 ≤ B ^ 2 * ((1 / y ^ 2) * horizontalMass F.val y) := by
    have hypos := hb.trans_le hy.1
    have hcoef := smooth_coefficient_sq_le_horizontalMass F.property.2.1 (smooth_horizontal_periodic F) n hypos
    have hscale : 1 ≤ B ^ 2 / y ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hypos)).mpr
      nlinarith [hy.2]
    calc
      _ ≤ horizontalMass F.val y := hcoef
      _ ≤ (B ^ 2 / y ^ 2) * horizontalMass F.val y :=
        le_mul_of_one_le_left (horizontalMass_nonneg _ _) hscale
      _ = _ := by ring
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
  have hlocal := setIntegral_mono_on hci (hmi.const_mul (B ^ 2)) measurableSet_Icc hpoint
  rw [integral_const_mul] at hlocal
  have hsub : (∫ y in Icc b B, (1 / y ^ 2) * horizontalMass F.val y) ≤
      ∫ y in Ici b, (1 / y ^ 2) * horizontalMass F.val y := setIntegral_mono_set hM.1
    (Filter.Eventually.of_forall (fun y => mul_nonneg (by positivity) (horizontalMass_nonneg _ _)))
    (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))
  have hp := (invariant_integrable_highStrip_and_integral_le hN _
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun g z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 g z))
    ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2) hb).2
  calc
    _ ≤ B ^ 2 * ∫ y in Icc b B, (1 / y ^ 2) * horizontalMass F.val y := hlocal
    _ ≤ B ^ 2 * ∫ y in Ici b, (1 / y ^ 2) * horizontalMass F.val y :=
      mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
    _ = B ^ 2 * ∫ z in highStrip b, ‖F.val z‖ ^ 2 := congrArg (B ^ 2 * ·) hM.2
    _ ≤ B ^ 2 * ((1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by ring

/-- The vertical derivative of each genuine height Fourier coefficient has a uniform local `L²`
budget from the actual surface Dirichlet energy. -/
theorem smooth_fourier_height_derivative_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (n : ℤ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in b..B, ‖heightFourierCoefficient (verticalDerivative F.val) n y‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hEh := energy_integrable_highStrip hN F hE hb
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖verticalDerivative F.val z‖ ^ 2) (highStrip b) := by
    apply hEh.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (F.property.2.1.verticalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hAc : IntegrableOn (fun z => z.im ^ 2 * (1 : ℝ) * ‖verticalDerivative F.val z‖ ^ 2)
      (highStrip b) := by simpa only [mul_one] using hA
  have hD := weighted_highStrip_integral (F := verticalDerivative F.val) (w := fun _ => 1) hb hAc
  simp only [one_mul, mul_one] at hD
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient (verticalDerivative F.val) n y‖ ^ 2)
      (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1.verticalDerivative n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
  have hlocal := setIntegral_mono_on hci
    (hD.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)) measurableSet_Icc
    (fun y hy => smooth_coefficient_sq_le_horizontalMass F.property.2.1.verticalDerivative
      (verticalDerivative_periodic F.property.2.1 (smooth_horizontal_periodic F)) n (hb.trans_le hy.1))
  have hsub : (∫ y in Icc b B, horizontalMass (verticalDerivative F.val) y) ≤
      ∫ y in Ici b, horizontalMass (verticalDerivative F.val) y := setIntegral_mono_set hD.1
    (Filter.Eventually.of_forall (fun y => horizontalMass_nonneg _ y))
    (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))
  have hDE : (∫ y in Ici b, horizontalMass (verticalDerivative F.val) y) ≤
      ∫ z in highStrip b, PeriodizationEnergy.energy F.val z := by
    rw [hD.2]
    apply integral_mono hA hEh
    intro z
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  exact hlocal.trans (hsub.trans (hDE.trans (smooth_energy_highStrip_bound hN F hE hb)))

end

end Erdos287.SpectralGap
