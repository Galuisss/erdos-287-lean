module

public import Erdos287.SpectralGap.HighStripCoordinates
public import Erdos287.SpectralGap.CuspPackingReal

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

theorem smooth_square_mass_integrable_highStrip {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖F.val z‖ ^ 2) (highStrip b) := by
  exact (invariant_integrable_highStrip_and_integral_le hN _
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun g z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 g z))
    ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2) hb).1

lemma smooth_horizontal_periodic {N : ℕ} (F : smoothL2Domain N) (k : ℤ) (z : UpperHalfPlane) :
    F.val ((k : ℝ) +ᵥ z) = F.val z := by
  have hh := invariant_gamma_of_effective F.property.1 (translation N k) z
  change F.val ((ModularGroup.T ^ k) • z) = _ at hh
  rwa [UpperHalfPlane.modular_T_zpow_smul] at hh

/-- The actual hyperbolic mass above height `b` is controlled by the actual surface Dirichlet
energy, uniformly over all smooth zero-constant-term vectors. -/
theorem smooth_cusp_tail_le_energy {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b : ℝ} (hb : 0 < b)
    (hzero : ∀ᵐ y ∂volume.restrict (Ici b), heightFourierCoefficient F.val 0 y = 0) :
    (∫ z in highStrip b, ‖F.val z‖ ^ 2) ≤
      (1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b)) *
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
  have hmass := smooth_square_mass_integrable_highStrip hN F hb
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖F.val z‖ ^ 2 = ‖F.val z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hMc : IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F.val z‖ ^ 2)
      (highStrip b) := by simp_rw [hcancel]; exact hmass
  have hM := weighted_highStrip_integral (F := F.val) (w := fun y => 1 / y ^ 2) hb hMc
  simp_rw [hcancel] at hM
  have htail := cusp_horizontal_tail_le F.property.2.1 (smooth_horizontal_periodic F) hb hzero hD.1
  have hDE : (∫ y in Ici b, horizontalMass (horizontalDerivative F.val) y) ≤
      ∫ z in highStrip b, PeriodizationEnergy.energy F.val z := by
    rw [hD.2]
    apply integral_mono hA hEh
    intro z
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  calc
    _ = ∫ y in Ici b, (1 / y ^ 2) * horizontalMass F.val y := hM.2.symm
    _ ≤ (1 / b ^ 2) * ∫ y in Ici b, horizontalMass (horizontalDerivative F.val) y := htail
    _ ≤ (1 / b ^ 2) * ∫ z in highStrip b, PeriodizationEnergy.energy F.val z :=
      mul_le_mul_of_nonneg_left hDE (by positivity)
    _ ≤ (1 / b ^ 2) * ((1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) :=
      mul_le_mul_of_nonneg_left (smooth_energy_highStrip_bound hN F hE hb) (by positivity)
    _ = _ := by ring

end

end Erdos287.SpectralGap
