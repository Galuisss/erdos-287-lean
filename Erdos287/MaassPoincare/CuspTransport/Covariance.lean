module

public import Erdos287.MaassPoincare.CuspTransport.Unitary
public import Erdos287.MaassPoincare.SmoothDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff MatrixGroups ComplexConjugate

lemma realMobius_derivative_height (g : SL(2, ℝ)) (z : UpperHalfPlane) :
    z.im ^ 2 * ‖(1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2‖ ^ 2 =
      (g • z).im ^ 2 := by
  have him : (g • z).im = z.im / Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z) := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    simp only [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  rw [him]
  simp only [norm_div, norm_one, norm_pow, Complex.normSq_eq_norm_sq, div_pow]
  ring

/-- Exact covariance of the genuine positive hyperbolic Laplacian under an actual modular matrix. -/
lemma hyperbolicLaplacian_realMobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℝ))
    (z : UpperHalfPlane)
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) ((g • z : UpperHalfPlane) : ℂ)) :
    hyperbolicLaplacian (fun w => f (g • w)) z = hyperbolicLaplacian f (g • z) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe g
  have hg : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℂ 2 G (z : ℂ) := (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2) (z : ℂ) := by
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
      ((‖(1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2‖ ^ 2 : ℝ) •
        (Δ F) (G (z : ℂ))) =
    (-((g • z).im ^ 2) : ℝ) • (Δ F) ((g • z : UpperHalfPlane) : ℂ)
  rw [smul_smul, neg_mul, realMobius_derivative_height]
  simp only [G, UpperHalfPlane.ofComplex_apply]

lemma coordinateDerivative_realMobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℝ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    coordinateDerivative (fun w => f (g • w)) z =
      (coordinateDerivative f (g • z)).comp
        (((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe g
  have hg : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by rw [hdet]; norm_num
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2) (z : ℂ) := by
    simpa only [hdet, Complex.ofReal_one] using!
      (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
  have hF : HasFDerivAt F (coordinateDerivative f (g • z)) (G (z : ℂ)) := by
    simpa only [F, coordinateDerivative, G, UpperHalfPlane.ofComplex_apply] using hf.hasFDerivAt
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  change fderiv ℝ (fun w => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) = _
  rw [he]
  exact (hF.comp _ hder.complexToReal_fderiv).fderiv

/-- Exact intrinsic energy covariance under an actual modular matrix. -/
lemma dirichletDensity_realMobius {f h : UpperHalfPlane → ℂ} (g : SL(2, ℝ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ))
    (hh : DifferentiableAt ℝ (fun w => h (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    dirichletDensity (fun w => f (g • w)) (fun w => h (g • w)) z =
      dirichletDensity f h (g • z) := by
  unfold dirichletDensity
  rw [coordinateDerivative_realMobius g z hf, coordinateDerivative_realMobius g z hh]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  have he := linear_conformal_pairing (coordinateDerivative f (g • z))
    (coordinateDerivative h (g • z)) ((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2)
  rw [mul_comm Complex.I] at he
  rw [he, smul_smul, realMobius_derivative_height]


/-- Genuine coordinate smoothness is preserved by every real determinant-one Möbius action. -/
lemma coordinateSmooth_realMobius {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f)
    (g : SL(2, ℝ)) : CoordinateSmooth (fun z => f (g • z)) := by
  intro z
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 := Matrix.SpecialLinearGroup.det_coe g
  have hg : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℝ ∞ G (z : ℂ) :=
    (UpperHalfPlane.analyticAt_smul hg z).contDiffAt.restrict_scalars ℝ
  have hF : ContDiffAt ℝ ∞ F (G (z : ℂ)) := by
    simpa only [F, G, UpperHalfPlane.ofComplex_apply] using hf (g • z)
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  rw [he]
  exact hF.comp _ hG

end Erdos287.MaassPoincare
