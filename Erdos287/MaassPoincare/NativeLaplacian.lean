module

public import Erdos287.MaassPoincare.SecondChainRule
public import Erdos287.MaassPoincare.ConformalTrace

@[expose] public section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff

lemma complexMk_horizontal_hasDerivAt (y x : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
  have hbase : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := x))
  have he : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [he]
  exact hbase.add_const _

lemma complexMk_vertical_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := by
  have hbase : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := y))
  have he : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [he]
  simpa only [one_mul] using! (hbase.mul_const Complex.I).const_add (x : ℂ)

lemma complexMk_horizontal_second (y x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (⟨t, y⟩ : ℂ)) x = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun _ => 1 :=
    funext (fun t => (complexMk_horizontal_hasDerivAt y t).deriv)
  rw [he]
  simp

lemma complexMk_vertical_second (x y : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (⟨x, t⟩ : ℂ)) y = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun _ => Complex.I :=
    funext (fun t => (complexMk_vertical_hasDerivAt x t).deriv)
  rw [he]
  simp

lemma horizontal_second_eq_hessian {F : ℂ → ℂ} {w : ℂ} (hF : ContDiffAt ℝ 2 F w) :
    iteratedDeriv 2 (fun x : ℝ => F ⟨x, w.im⟩) w.re =
      (iteratedFDeriv ℝ 2 F w) ![1, 1] := by
  have hline : ContDiffAt ℝ 2 (fun x : ℝ => (⟨x, w.im⟩ : ℂ)) w.re :=
    (complexMk_horizontal_contDiff w.im).contDiffAt.of_le (by simp)
  have hh := iteratedDeriv_two_vcomp hF hline
  simpa only [Function.comp_def, (complexMk_horizontal_hasDerivAt w.im w.re).deriv,
    complexMk_horizontal_second, map_zero, add_zero] using! hh

lemma vertical_second_eq_hessian {F : ℂ → ℂ} {w : ℂ} (hF : ContDiffAt ℝ 2 F w) :
    iteratedDeriv 2 (fun y : ℝ => F ⟨w.re, y⟩) w.im =
      (iteratedFDeriv ℝ 2 F w) ![Complex.I, Complex.I] := by
  have hline : ContDiffAt ℝ 2 (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) w.im :=
    (complexMk_vertical_contDiff w.re).contDiffAt.of_le (by simp)
  have hh := iteratedDeriv_two_vcomp hF hline
  simpa only [Function.comp_def, (complexMk_vertical_hasDerivAt w.re w.im).deriv,
    complexMk_vertical_second, map_zero, add_zero] using! hh

/-- The native real-Hilbert-plane Laplacian equals the actual two coordinate second derivatives. -/
lemma planeLaplacian_eq_coordinates {F : ℂ → ℂ} {w : ℂ} (hF : ContDiffAt ℝ 2 F w) :
    (Δ F) w = iteratedDeriv 2 (fun x : ℝ => F ⟨x, w.im⟩) w.re +
      iteratedDeriv 2 (fun y : ℝ => F ⟨w.re, y⟩) w.im := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, horizontal_second_eq_hessian hF,
    vertical_second_eq_hessian hF]

/-- The coordinate hyperbolic Laplacian is exactly `-y²` times mathlib's native plane Laplacian. -/
lemma hyperbolicLaplacian_eq_native {f : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    hyperbolicLaplacian f z =
      (-(z.im ^ 2) : ℝ) • (Δ (fun w => f (UpperHalfPlane.ofComplex w))) (z : ℂ) := by
  rw [planeLaplacian_eq_coordinates hf]
  rfl

end Erdos287.MaassPoincare
