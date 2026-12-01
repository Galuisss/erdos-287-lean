module

public import Erdos287.MaassPoincare.NativeLaplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff Topology

lemma horizontal_deriv_eq_fderiv {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℝ G w) :
    deriv (fun x : ℝ => G ⟨x, w.im⟩) w.re = fderiv ℝ G w 1 := by
  simpa only [Function.comp_def] using!
    (hG.hasFDerivAt.comp_hasDerivAt w.re (complexMk_horizontal_hasDerivAt w.im w.re)).deriv

lemma vertical_deriv_eq_fderiv {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℝ G w) :
    deriv (fun y : ℝ => G ⟨w.re, y⟩) w.im = fderiv ℝ G w Complex.I := by
  simpa only [Function.comp_def] using!
    (hG.hasFDerivAt.comp_hasDerivAt w.im (complexMk_vertical_hasDerivAt w.re w.im)).deriv

/-- The actual real-plane Laplacian chain rule, with both Hessian and curvature terms. -/
lemma planeLaplacian_comp {F G : ℂ → ℂ} {w : ℂ}
    (hF : ContDiffAt ℝ 2 F (G w)) (hG : ContDiffAt ℝ 2 G w) :
    (Δ (F ∘ G)) w =
      (iteratedFDeriv ℝ 2 F (G w)) ![fderiv ℝ G w 1, fderiv ℝ G w 1] +
      (iteratedFDeriv ℝ 2 F (G w)) ![fderiv ℝ G w Complex.I, fderiv ℝ G w Complex.I] +
      fderiv ℝ F (G w) ((Δ G) w) := by
  have hx : ContDiffAt ℝ 2 (fun x : ℝ => G ⟨x, w.im⟩) w.re :=
    hG.comp w.re ((complexMk_horizontal_contDiff w.im).contDiffAt.of_le (by simp))
  have hy : ContDiffAt ℝ 2 (fun y : ℝ => G ⟨w.re, y⟩) w.im :=
    hG.comp w.im ((complexMk_vertical_contDiff w.re).contDiffAt.of_le (by simp))
  rw [planeLaplacian_eq_coordinates (hF.comp w hG)]
  have hcx := iteratedDeriv_two_vcomp hF hx
  have hcy := iteratedDeriv_two_vcomp hF hy
  simp only [Function.comp_def] at hcx hcy ⊢
  rw [hcx, hcy, horizontal_deriv_eq_fderiv (hG.differentiableAt (by norm_num)),
    vertical_deriv_eq_fderiv (hG.differentiableAt (by norm_num)),
    planeLaplacian_eq_coordinates hG, map_add]
  abel

/-- Holomorphic changes of coordinate scale the real-plane Laplacian by the squared derivative. -/
lemma planeLaplacian_comp_holomorphic {F G : ℂ → ℂ} {w a : ℂ}
    (hF : ContDiffAt ℝ 2 F (G w)) (hG : ContDiffAt ℂ 2 G w)
    (hd : HasDerivAt G a w) :
    (Δ (F ∘ G)) w = (‖a‖ ^ 2 : ℝ) • (Δ F) (G w) := by
  rw [planeLaplacian_comp hF (hG.restrict_scalars ℝ)]
  have hh : (Δ G) w = 0 := hG.harmonicAt.2.eq_of_nhds
  rw [hh, map_zero, add_zero, hd.complexToReal_fderiv.fderiv]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [mul_comm a Complex.I] using
    bilinear_conformal_trace (fderiv ℝ (fderiv ℝ F) (G w)) a

end Erdos287.MaassPoincare
