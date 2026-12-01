import Erdos287.KuznetsovRadial.GeometricProfile
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact logarithmic height and hyperbolic slope coordinates for the actual DI convolution. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

theorem integral_comp_sinh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ u : ℝ, Real.cosh u • f (Real.sinh u)) = ∫ s : ℝ, f s := by
  have him : Real.sinh '' (univ : Set ℝ) = univ := by
    rw [image_univ, Real.sinh_surjective.range_eq]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt) Real.sinh_injective.injOn f
  simpa only [him, setIntegral_univ, abs_of_pos (Real.cosh_pos _)] using h.symm

theorem sqrt_one_add_sinh_sq (u : ℝ) : Real.sqrt (1 + Real.sinh u ^ 2) = Real.cosh u := by
  rw [show 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq u], Real.sqrt_sq (Real.cosh_pos u).le]

def diLogHeight (x R u : ℝ) : ℝ :=
  (x / (4 * Real.pi)) ^ 2 / (Real.exp R * Real.cosh u ^ 2)

def diLogProfileKernel (g h : ℝ → ℂ) (α β x R u : ℝ) : ℂ :=
  g (Real.exp R) * conj (h (diLogHeight x R u)) *
    Complex.exp ((2 * Real.pi * Complex.I) *
      ((Real.sinh u * (α * Real.exp R + β * diLogHeight x R u) : ℝ) : ℂ))

lemma diProfile_log_sinh_integrand (g h : ℝ → ℂ) (α β x R u : ℝ) :
    Real.exp R • (Real.cosh u •
      geometricProfileKernel g h α β (x / (4 * Real.pi)) (Real.exp R) (Real.sinh u)) =
        diLogProfileKernel g h α β x R u := by
  have hden : 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  unfold geometricProfileKernel diLogProfileKernel diLogHeight
  rw [sqrt_one_add_sinh_sq, hden, smul_smul, smul_smul,
    show Real.exp R * Real.cosh u * (1 / (Real.exp R * Real.cosh u)) = 1 by
      field_simp, one_smul]

/-- The rational-phase geometric Gram convolution in two genuine full-line coordinates. -/
theorem diGeometricProfile_eq_log_sinh (g h : ℝ → ℂ) (α β x : ℝ) :
    diGeometricProfile g h α β x =
      ∫ R : ℝ, ∫ u : ℝ, diLogProfileKernel g h α β x R u := by
  unfold diGeometricProfile geometricProfile
  rw [← integral_comp_exp (fun r => ∫ s : ℝ,
    geometricProfileKernel g h α β (x / (4 * Real.pi)) r s)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro R
  dsimp only
  rw [← integral_comp_sinh (fun s =>
    geometricProfileKernel g h α β (x / (4 * Real.pi)) (Real.exp R) s), ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall (diProfile_log_sinh_integrand g h α β x R)

end

end Erdos287.KuznetsovRadial
