module

public import Erdos287.MaassPoincare.StripEnergyDensity.CircleProjection
public import Erdos287.MaassPoincare.LiftFourierL2

@[expose] public section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter ContinuousMap
open scoped Topology ComplexConjugate

noncomputable section

/-- The actual finite Fourier truncation in upper-half-plane coordinates. -/
def partialSum (I : Finset ℤ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ n ∈ I, coefficient F n z.im * phase n z.re

/-- The true horocycle function as a continuous function on the width-one circle. -/
def horocycleFunction {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    C(AddCircle (1 : ℝ), ℂ) := by
  have he : UpperHalfPlane.ofComplex (⟨1, y⟩ : ℂ) =
      (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex (⟨0, y⟩ : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨1, y⟩ : ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨0, y⟩ : ℂ)) hy]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd]
  have hboundary : F (UpperHalfPlane.ofComplex ⟨0, y⟩) = F (UpperHalfPlane.ofComplex ⟨1, y⟩) := by
    rw [he]
    simpa only [Int.cast_one] using (hper 1 (UpperHalfPlane.ofComplex ⟨0, y⟩)).symm
  exact ⟨AddCircle.liftIco (1 : ℝ) 0 (fun x => F (UpperHalfPlane.ofComplex ⟨x, y⟩)),
    AddCircle.liftIco_zero_continuous hboundary (hF.horizontal y hy).continuous.continuousOn⟩

lemma horocycleFunction_apply {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    horocycleFunction hF hper hy (x : AddCircle (1 : ℝ)) = F (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  change AddCircle.liftIco (1 : ℝ) 0 (fun t => F (UpperHalfPlane.ofComplex ⟨t, y⟩))
    (x : AddCircle (1 : ℝ)) = _
  exact AddCircle.liftIco_zero_coe_apply hx

lemma fourierCoeff_horocycleFunction {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    fourierCoeff (horocycleFunction hF hper hy) n = coefficient F n y := by
  rw [coefficient_eq n hy]
  change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0
    (fun x => F (UpperHalfPlane.ofComplex ⟨x, y⟩))) n = _
  rw [fourierCoeff_liftIco_eq]
  simpa only [zero_add] using! (heightFourierCoefficient_eq_fourierCoeffOn F n y).symm

lemma circleProjection_horocycle_apply {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y)
    (I : Finset ℤ) (x : ℝ) :
    circleProjection I (horocycleFunction hF hper hy) (x : AddCircle (1 : ℝ)) =
      partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  simp only [circleProjection, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    fourierCoeff_horocycleFunction, smul_eq_mul, StripFourierDensity.fourier_eq_phase]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  rfl

lemma horocycle_error_mass_eq_circle {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (I : Finset ℤ) :
    (∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) -
      partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) =
      ∫ t : AddCircle (1 : ℝ),
        ‖horocycleFunction hF hper hy t - circleProjection I (horocycleFunction hF hper hy) t‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  change ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) - partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 =
    ‖horocycleFunction hF hper hy (x : AddCircle (1 : ℝ)) -
      circleProjection I (horocycleFunction hF hper hy) (x : AddCircle (1 : ℝ))‖ ^ 2
  rw [horocycleFunction_apply hF hper hy hx, circleProjection_horocycle_apply]

lemma horocycle_mass_eq_circle {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) =
      ∫ t : AddCircle (1 : ℝ), ‖horocycleFunction hF hper hy t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  simpa only [partialSum, circleProjection, Finset.sum_empty, ContinuousMap.zero_apply, sub_zero]
    using horocycle_error_mass_eq_circle hF hper hy ∅

lemma horocycle_error_mass_le {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (I : Finset ℤ) :
    (∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) -
      partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) ≤
        ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 := by
  rw [horocycle_error_mass_eq_circle hF hper hy I, horocycle_mass_eq_circle hF hper hy]
  exact circle_error_mass_le I _

lemma horocycle_error_mass_tendsto {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun I : Finset ℤ => ∫ x in Ico (0 : ℝ) 1,
      ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) - partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2)
      atTop (𝓝 0) := by
  simpa only [horocycle_error_mass_eq_circle hF hper hy] using circle_error_mass_tendsto (horocycleFunction hF hper hy)

end

end Erdos287.MaassPoincare.StripEnergyDensity
