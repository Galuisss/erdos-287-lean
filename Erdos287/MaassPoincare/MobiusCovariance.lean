module

public import Erdos287.MaassPoincare.PlaneComposition
public import Erdos287.MaassPoincare.LaplacianHeight

@[expose] public section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff MatrixGroups

/-- The actual determinant-one Möbius action has precisely the conformal scale required by the
hyperbolic metric. -/
lemma mobius_derivative_height (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    z.im ^ 2 * ‖(1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2‖ ^ 2 =
      (g • z).im ^ 2 := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  simp only [norm_div, norm_one, norm_pow, Complex.normSq_eq_norm_sq, div_pow]
  ring

/-- Exact covariance of the genuine positive hyperbolic Laplacian under an actual modular matrix. -/
lemma hyperbolicLaplacian_mobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℤ))
    (z : UpperHalfPlane)
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) ((g • z : UpperHalfPlane) : ℂ)) :
    hyperbolicLaplacian (fun w => f (g • w)) z = hyperbolicLaplacian f (g • z) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have hg : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℂ 2 G (z : ℂ) := (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2) (z : ℂ) := by
    simpa only [hdet, Complex.ofReal_one] using!
      (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
  have hF : ContDiffAt ℝ 2 F (G (z : ℂ)) := by simpa only [G, UpperHalfPlane.ofComplex_apply] using hf
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  have hs : ContDiffAt ℝ 2 (fun w => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
    rw [he]
    exact hF.comp _ (hG.restrict_scalars ℝ)
  rw [hyperbolicLaplacian_eq_native hs, hyperbolicLaplacian_eq_native hf, he,
    planeLaplacian_comp_holomorphic hF hG hder]
  change (-(z.im ^ 2) : ℝ) •
      ((‖(1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2‖ ^ 2 : ℝ) •
        (Δ F) (G (z : ℂ))) =
    (-((g • z).im ^ 2) : ℝ) • (Δ F) ((g • z : UpperHalfPlane) : ℂ)
  rw [smul_smul, neg_mul, mobius_derivative_height]
  simp only [G, UpperHalfPlane.ofComplex_apply]

/-- The actual Laplacian of a coset summand is the summand of the explicit transformed seed. -/
lemma hyperbolicLaplacian_term {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (q : CuspCoset N) (z : UpperHalfPlane) :
    hyperbolicLaplacian (term n φ q) z = term n (laplacianHeight n φ) q z := by
  induction q using Quotient.inductionOn with | h g =>
    change hyperbolicLaplacian (fun w => seed n φ (g.val • w)) z =
      seed n (laplacianHeight n φ) (g.val • z)
    have hs : ContDiffAt ℝ 2 (fun w => seed n φ (UpperHalfPlane.ofComplex w))
        ((g.val • z : UpperHalfPlane) : ℂ) := by
      simpa only [one_smul] using
        (seed_action_contDiffAt n hφ 1 (g.val • z).im_pos).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    rw [hyperbolicLaplacian_mobius g.val z hs, hyperbolicLaplacian_seed]

/-- The genuine hyperbolic differential operator acts on a smooth compact-height Poincaré function
by the explicit one-dimensional height operator, with all second derivatives interchanged. -/
lemma hyperbolicLaplacian_series_eq {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) :
    hyperbolicLaplacian (series N n φ) z = series N n (laplacianHeight n φ) z := by
  rw [hyperbolicLaplacian_series hN n hφ hb hcut]
  exact tsum_congr (fun q => hyperbolicLaplacian_term n hφ q z)

end Erdos287.MaassPoincare
