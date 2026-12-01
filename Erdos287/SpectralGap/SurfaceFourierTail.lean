module

public import Erdos287.SpectralGap.FourierTail
public import Erdos287.SpectralGap.BoxCoordinates
public import Erdos287.SpectralGap.FiniteFourierCompact

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

/-- Uniform finite Fourier approximation on a genuine bounded cusp rectangle, paid for entirely
by the actual surface Dirichlet energy. -/
theorem smooth_box_fourier_tail_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) (K : ℕ) :
    (K : ℝ) ^ 2 * (∫ z in cuspBox b B,
      ‖F.val z - clippedPartialSum F (horizontalCutoff K) hb hbB z‖ ^ 2) ≤
      (1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let I := horizontalCutoff K
  let G : UpperHalfPlane → ℂ := fun z => F.val z - partialSum I F.val z
  have hGcut (z : UpperHalfPlane) (hz : z ∈ cuspBox b B) :
      G z = F.val z - clippedPartialSum F I hb hbB z := by
    rw [clippedPartialSum_eq F I hb hbB z ⟨hz.1.2, hz.2⟩]
  have hGc : Continuous (fun z => F.val z - clippedPartialSum F I hb hbB z) :=
    F.property.2.1.continuous.sub (clippedPartialSum F I hb hbB).continuous
  have hGi : IntegrableOn (fun z => ‖G z‖ ^ 2) (cuspBox b B) := by
    apply ((hGc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_heightBox hb B)).mono_set
      (cuspBox_subset_heightBox b B) |>.congr_fun
        (fun z hz => by rw [hGcut z hz]; rfl) (measurableSet_cuspBox b B)
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖G z‖ ^ 2 = ‖G z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hGci : IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖G z‖ ^ 2) (cuspBox b B) := by
    simp_rw [hcancel]
    exact hGi
  have hM := weighted_box_integral (F := G) (w := fun y => 1 / y ^ 2) hb hGci
  simp_rw [hcancel] at hM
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
  have hDE : (∫ y in Icc b B, horizontalMass (horizontalDerivative F.val) y) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
    apply (setIntegral_mono_set hD.1
      (Filter.Eventually.of_forall (fun y => horizontalMass_nonneg _ y))
      (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))).trans
    rw [hD.2]
    apply (integral_mono hA hEh (fun z => ?_)).trans (smooth_energy_highStrip_bound hN F hE hb)
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hpoint (y : ℝ) (hy : y ∈ Icc b B) :
      (K : ℝ) ^ 2 * ((1 / y ^ 2) * horizontalMass G y) ≤
        (1 / b ^ 2) * horizontalMass (horizontalDerivative F.val) y := by
    have hypos := hb.trans_le hy.1
    have ht := horizontal_fourier_tail_le F.property.2.1 (smooth_horizontal_periodic F) hypos K
    have hw : 1 / y ^ 2 ≤ 1 / b ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hb) (by nlinarith [hy.1])
    calc
      _ = (1 / y ^ 2) * ((K : ℝ) ^ 2 * horizontalMass G y) := by ring
      _ ≤ (1 / y ^ 2) * horizontalMass (horizontalDerivative F.val) y :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (horizontalMass_nonneg _ _)
  have hInt := setIntegral_mono_on (hM.1.const_mul ((K : ℝ) ^ 2))
    ((hD.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)).const_mul (1 / b ^ 2))
    measurableSet_Icc hpoint
  rw [integral_const_mul, integral_const_mul, hM.2] at hInt
  have heq : (∫ z in cuspBox b B, ‖G z‖ ^ 2) =
      ∫ z in cuspBox b B, ‖F.val z - clippedPartialSum F I hb hbB z‖ ^ 2 :=
    setIntegral_congr_fun (measurableSet_cuspBox b B) (fun z hz => by rw [hGcut z hz])
  rw [heq] at hInt
  exact hInt.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hDE (show 0 ≤ 1 / b ^ 2 by positivity))

end

end Erdos287.SpectralGap
