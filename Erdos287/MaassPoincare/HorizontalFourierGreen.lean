module

public import Erdos287.MaassPoincare.CoordinateProducts

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

def horizontalDerivative (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  coordinateDerivative F z 1

lemma CoordinateSmooth.horizontalDerivative_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : Continuous (horizontalDerivative F) :=
  hF.coordinateDerivative_continuous.clm_apply continuous_const

lemma horizontalDerivative_eq_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (x y : ℝ) (hy : 0 < y) :
    horizontalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) =
      deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨t, y⟩)) x := by
  have hs := (hF (horocyclePoint x y hy)).differentiableAt (by simp)
  have he := horizontal_deriv_eq_fderiv hs
  change deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨t, y⟩)) x =
    coordinateDerivative F (horocyclePoint x y hy) 1 at he
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  exact he.symm

lemma integral_phase_conj_eq (n : ℤ) (F : UpperHalfPlane → ℂ) (y : ℝ) :
    (∫ x in (0 : ℝ)..1, phase n x * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩))) =
      conj (heightFourierCoefficient F n y) := by
  have hh := integral_coordinatePairing_horizontal n (fun _ => 1) F y
  simp only [coordinatePairing, one_mul] at hh
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  exact hh

lemma phase_second_explicit (n : ℤ) (x : ℝ) :
    iteratedDeriv 2 (phase n) x =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * phase n x := by
  rw [iteratedDeriv_phase]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The actual width-one Fourier coefficient obeys the horizontal Green identity. Its boundary
cancellation is supplied by the actual integral translation matrix in the congruence group. -/
lemma heightFourierCoefficient_horizontal_green {N : ℕ} (n : ℤ) (F : smoothL2Domain N)
    (y : ℝ) (hy : 0 < y) :
    (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * conj (heightFourierCoefficient F.val n y) =
      ((n : ℂ) * (2 * Real.pi * Complex.I)) *
        conj (heightFourierCoefficient (horizontalDerivative F.val) n y) := by
  have hh := integral_phase_second_mul_conj n (F.property.2.1.horizontal y hy)
    (smoothL2Domain_horizontal_boundary F y hy)
  have hl : (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (phase n) x *
      conj (F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) =
      -((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) *
        conj (heightFourierCoefficient F.val n y)) := by
    simp_rw [phase_second_explicit]
    rw [show (fun x : ℝ =>
        -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * phase n x *
          conj (F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) =
        fun x => -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) *
          (phase n x * conj (F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) from by funext x; ring]
    rw [intervalIntegral.integral_const_mul, integral_phase_conj_eq, neg_mul]
  have hr : (∫ x in (0 : ℝ)..1, deriv (phase n) x *
      conj (deriv (fun t : ℝ => F.val (UpperHalfPlane.ofComplex ⟨t, y⟩)) x)) =
      ((n : ℂ) * (2 * Real.pi * Complex.I)) *
        conj (heightFourierCoefficient (horizontalDerivative F.val) n y) := by
    have he : (fun x : ℝ => deriv (phase n) x *
        conj (deriv (fun t : ℝ => F.val (UpperHalfPlane.ofComplex ⟨t, y⟩)) x)) =
        fun x => ((n : ℂ) * (2 * Real.pi * Complex.I)) *
          (phase n x * conj (horizontalDerivative F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) := by
      funext x
      rw [(phase_hasDerivAt n x).deriv, horizontalDerivative_eq_deriv F.property.2.1 x y hy]
      ring
    rw [he, intervalIntegral.integral_const_mul, integral_phase_conj_eq]
  rw [hl, hr] at hh
  exact neg_injective hh

end

end Erdos287.MaassPoincare
