module

public import Erdos287.SpectralGap.StripMeanProjection
public import Erdos287.SpectralGap.PeriodicCuspTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

theorem horizontalMass_le_mean_add_derivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {y : ℝ} (hy : 0 < y) :
    horizontalMass F y ≤ ‖heightFourierCoefficient F 0 y‖ ^ 2 +
      horizontalMass (horizontalDerivative F) y := by
  classical
  have hFsum := hasSum_coefficient_sq hF hper hy
  have hDsum := hasSum_coefficient_sq hF.horizontalDerivative
    (horizontalDerivative_periodic hF hper) hy
  apply hasSum_le _ hFsum ((hasSum_ite_eq (0 : ℤ) (‖heightFourierCoefficient F 0 y‖ ^ 2)).add hDsum)
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, coefficient_eq 0 hy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · simp only [if_neg hn, zero_add]
    rw [coefficient_horizontalDerivative hF hper, norm_mul, norm_mul, norm_mul,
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

lemma horizontalMass_stripMean (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) :
    horizontalMass (stripMean F) y = ‖heightFourierCoefficient F 0 y‖ ^ 2 := by
  unfold horizontalMass
  have he (x : ℝ) : ‖stripMean F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))‖ ^ 2 =
      ‖heightFourierCoefficient F 0 y‖ ^ 2 := by
    dsimp only [stripMean]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  simp_rw [he]
  simp

/-- The actual cusp tail estimate with its explicit constant-term defect retained. -/
theorem periodic_cusp_tail_le_mean_add_energy {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b)
    (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b))
    (hEnergy : IntegrableOn (PeriodizationEnergy.energy F) (highStrip b)) :
    (∫ z in highStrip b, ‖F z‖ ^ 2) ≤
      (∫ z in highStrip b, ‖stripMean F z‖ ^ 2) +
        (1 / b ^ 2) * ∫ z in highStrip b, PeriodizationEnergy.energy F z := by
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2) (highStrip b) := by
    apply hEnergy.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (hF.horizontalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hD := weighted_highStrip_integral (F := horizontalDerivative F) (w := fun _ => 1) hb
    (show IntegrableOn (fun z => z.im ^ 2 * 1 * ‖horizontalDerivative F z‖ ^ 2) (highStrip b)
      by simpa only [mul_one] using hA)
  simp only [one_mul, mul_one] at hD
  have hcancel (G : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
      z.im ^ 2 * (1 / z.im ^ 2) * ‖G z‖ ^ 2 = ‖G z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2) (highStrip b)
      by simp_rw [hcancel]; exact hMass)
  have hp := stripMean_memLp hF hper hb hMass
  have hP := weighted_highStrip_integral (F := stripMean F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖stripMean F z‖ ^ 2) (highStrip b) by
      simp_rw [hcancel]
      exact (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp)
  simp_rw [hcancel] at hM hP
  rw [← hM.2, ← hP.2]
  have hi : (∫ y in Ici b, (1 / y ^ 2) * horizontalMass F y) ≤
      (∫ y in Ici b, (1 / y ^ 2) * horizontalMass (stripMean F) y) +
        (1 / b ^ 2) * ∫ y in Ici b, horizontalMass (horizontalDerivative F) y := by
    rw [← integral_const_mul, ← integral_add hP.1 (hD.1.const_mul _)]
    apply integral_mono_ae hM.1 (hP.1.add (hD.1.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hyp := hb.trans_le hy
    have hm := horizontalMass_le_mean_add_derivative hF hper hyp
    rw [← horizontalMass_stripMean F hyp] at hm
    have hw : 1 / y ^ 2 ≤ 1 / b ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hb)
      change b ≤ y at hy
      nlinarith
    have hw0 : 0 ≤ (1 / y ^ 2 : ℝ) := one_div_nonneg.mpr (sq_nonneg _)
    have hfirst := mul_le_mul_of_nonneg_left hm hw0
    have hsecond := mul_le_mul_of_nonneg_right hw (horizontalMass_nonneg (horizontalDerivative F) y)
    change (1 / y ^ 2) * horizontalMass F y ≤
      (1 / y ^ 2) * horizontalMass (stripMean F) y +
        (1 / b ^ 2) * horizontalMass (horizontalDerivative F) y
    rw [mul_add] at hfirst
    linarith
  apply hi.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (sq_nonneg _))
  rw [hD.2]
  apply integral_mono hA hEnergy
  intro z
  rw [PeriodizationEnergy.energy_eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

end

end Erdos287.SpectralGap
