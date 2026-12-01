module

public import Erdos287.MaassPoincare.LaplacianSeries
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

namespace Erdos287.MaassPoincare

lemma bilinear_conformal_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (a : ℂ) :
    B a a + B (Complex.I * a) (Complex.I * a) =
      (‖a‖ ^ 2 : ℝ) • (B 1 1 + B Complex.I Complex.I) := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im a).symm
  have hIa : Complex.I * a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
  have hn : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn]
  calc
    B a a + B (Complex.I * a) (Complex.I * a) =
      B (a.re • (1 : ℂ) + a.im • Complex.I) (a.re • (1 : ℂ) + a.im • Complex.I) +
      B ((-a.im) • (1 : ℂ) + a.re • Complex.I) ((-a.im) • (1 : ℂ) + a.re • Complex.I) := by
        rw [← ha, ← hIa]
    _ = (a.re ^ 2 + a.im ^ 2 : ℝ) • (B 1 1 + B Complex.I Complex.I) := by
      simp only [map_add, map_smul, add_apply, smul_apply]
      simp only [Complex.real_smul]
      push_cast
      ring

end Erdos287.MaassPoincare
