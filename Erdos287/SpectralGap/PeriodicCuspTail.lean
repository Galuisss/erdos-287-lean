module

public import Erdos287.SpectralGap.CuspTail
public import Erdos287.SpectralGap.HighStripCoordinates
public import Erdos287.MaassPoincare.PeriodizationEnergy.Pointwise

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

/-- The genuine energy tail inequality in any smooth periodic cusp coordinate. -/
theorem periodic_cusp_tail_le_energy {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b)
    (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b))
    (hEnergy : IntegrableOn (PeriodizationEnergy.energy F) (highStrip b))
    (hzero : ∀ᵐ y ∂volume.restrict (Ici b), heightFourierCoefficient F 0 y = 0) :
    (∫ z in highStrip b, ‖F z‖ ^ 2) ≤ (1 / b ^ 2) *
      ∫ z in highStrip b, PeriodizationEnergy.energy F z := by
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2) (highStrip b) := by
    apply hEnergy.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (hF.horizontalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hAc : IntegrableOn (fun z => z.im ^ 2 * (1 : ℝ) * ‖horizontalDerivative F z‖ ^ 2)
      (highStrip b) := by simpa only [mul_one] using hA
  have hD := weighted_highStrip_integral (F := horizontalDerivative F) (w := fun _ => 1) hb hAc
  simp only [one_mul, mul_one] at hD
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2 = ‖F z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hMc : IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2)
      (highStrip b) := by simp_rw [hcancel]; exact hMass
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb hMc
  simp_rw [hcancel] at hM
  rw [← hM.2]
  apply (cusp_horizontal_tail_le hF hper hb hzero hD.1).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hD.2]
  apply integral_mono hA hEnergy
  intro z
  rw [PeriodizationEnergy.energy_eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

end

end Erdos287.SpectralGap
