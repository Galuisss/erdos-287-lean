module

public import Erdos287.MaassPoincare.CoordinateProducts

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma secondDeriv_support_height_interval (φ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : iteratedDeriv 2 φ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  rw [iteratedDeriv_two_eq] at hy
  exact deriv_support_height_interval (deriv φ)
    (fun _ h => deriv_support_height_interval φ hcut h) hy

lemma setIntegral_Ioi_eq_integral_of_height_support {f : ℝ → ℂ} {b B : ℝ}
    (hb : 0 < b) (hcut : ∀ y, f y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ y : ℝ, f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hn
  exact hy (hb.trans_le (hcut y hn).1)

/-- Actual vertical integration by parts against an arbitrary coordinate-smooth test function. -/
lemma coordinatePairing_vertical_green (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (x : ℝ) :
    (∫ y in Ioi (0 : ℝ), coordinatePairing n (iteratedDeriv 2 φ) F (x, y)) =
      -(∫ y in Ioi (0 : ℝ), coordinatePairing n (deriv φ) (verticalDerivative F) (x, y)) := by
  let ψ : ℝ → ℂ := fun y => F (UpperHalfPlane.ofComplex ⟨x, y⟩)
  have hg := integral_second_mul_conj_of_positive hφ (hF.vertical x) hb hcut
  have hl : (∫ y in Ioi (0 : ℝ), coordinatePairing n (iteratedDeriv 2 φ) F (x, y)) =
      phase n x * (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) := by
    rw [setIntegral_Ioi_eq_integral_of_height_support
      (f := fun y => coordinatePairing n (iteratedDeriv 2 φ) F (x, y)) hb
      (fun y hy => secondDeriv_support_height_interval φ hcut (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [coordinatePairing, ψ]
    ring
  have hr : (∫ y in Ioi (0 : ℝ), coordinatePairing n (deriv φ) (verticalDerivative F) (x, y)) =
      phase n x * (∫ y : ℝ, deriv φ y * conj (deriv ψ y)) := by
    have he : (∫ y in Ioi (0 : ℝ), coordinatePairing n (deriv φ) (verticalDerivative F) (x, y)) =
        ∫ y in Ioi (0 : ℝ), deriv φ y * phase n x * conj (deriv ψ y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change deriv φ y * phase n x * conj (verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩)) = _
      rw [verticalDerivative_eq_deriv hF x y hy]
    rw [he, setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => deriv_support_height_interval φ hcut (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [hl, hr, hg, mul_neg]

/-- Genuine height Green identity for the actual Fourier coefficients of a smooth function. Fubini
is justified by compact-height integrability of the coordinate products. -/
lemma heightFourierCoefficient_vertical_green (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient F n y)) =
      -(∫ y in Ioi (0 : ℝ), deriv φ y * conj (heightFourierCoefficient (verticalDerivative F) n y)) := by
  have hi2 := integrable_coordinatePairing n (contDiff_iteratedDeriv_two hφ).continuous
    hF.continuous hb (fun _ hy => secondDeriv_support_height_interval φ hcut hy)
  have hi1 := integrable_coordinatePairing n (contDiff_infty_iff_deriv.mp hφ).2.continuous
    hF.verticalDerivative_continuous hb (fun _ hy => deriv_support_height_interval φ hcut hy)
  have he2 : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient F n y)) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1, coordinatePairing n (iteratedDeriv 2 φ) F (x, y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    exact (integral_coordinatePairing_horizontal n (iteratedDeriv 2 φ) F y).symm
  have he1 : (∫ y in Ioi (0 : ℝ), deriv φ y * conj (heightFourierCoefficient (verticalDerivative F) n y)) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        coordinatePairing n (deriv φ) (verticalDerivative F) (x, y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    exact (integral_coordinatePairing_horizontal n (deriv φ) (verticalDerivative F) y).symm
  have hs2 := integral_integral_swap (f := fun x y => coordinatePairing n (iteratedDeriv 2 φ) F (x, y))
    (by apply hi2.congr; filter_upwards [] with p; rcases p with ⟨x, y⟩; rfl)
  have hs1 := integral_integral_swap (f := fun x y => coordinatePairing n (deriv φ) (verticalDerivative F) (x, y))
    (by apply hi1.congr; filter_upwards [] with p; rcases p with ⟨x, y⟩; rfl)
  rw [he2, he1, ← hs2, ← hs1, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  exact coordinatePairing_vertical_green n hφ hF hb hcut x

end Erdos287.MaassPoincare
