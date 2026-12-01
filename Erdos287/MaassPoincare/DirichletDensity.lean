module

public import Erdos287.MaassPoincare.MobiusCovariance

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff MatrixGroups ComplexConjugate

noncomputable section

/-- The actual real differential in the upper-half-plane coordinate chart. -/
def coordinateDerivative (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)

/-- The intrinsic Dirichlet density, expressed in the genuine cusp coordinates. -/
def dirichletDensity (f h : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (z.im ^ 2 : ℝ) •
    (coordinateDerivative f z 1 * conj (coordinateDerivative h z 1) +
      coordinateDerivative f z Complex.I * conj (coordinateDerivative h z Complex.I))

lemma linear_conformal_pairing (L M : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a * conj (M a) + L (Complex.I * a) * conj (M (Complex.I * a)) =
      (‖a‖ ^ 2 : ℝ) • (L 1 * conj (M 1) + L Complex.I * conj (M Complex.I)) := by
  exact bilinear_conformal_trace
    ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp L ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp M)) a

lemma coordinateDerivative_mobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℤ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    coordinateDerivative (fun w => f (g • w)) z =
      (coordinateDerivative f (g • z)).comp
        (((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have hg : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by rw [hdet]; norm_num
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2) (z : ℂ) := by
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
lemma dirichletDensity_mobius {f h : UpperHalfPlane → ℂ} (g : SL(2, ℤ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ))
    (hh : DifferentiableAt ℝ (fun w => h (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    dirichletDensity (fun w => f (g • w)) (fun w => h (g • w)) z =
      dirichletDensity f h (g • z) := by
  unfold dirichletDensity
  rw [coordinateDerivative_mobius g z hf, coordinateDerivative_mobius g z hh]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  have he := linear_conformal_pairing (coordinateDerivative f (g • z))
    (coordinateDerivative h (g • z)) ((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2)
  rw [mul_comm Complex.I] at he
  rw [he, smul_smul, mobius_derivative_height]

lemma dirichletDensity_conj (f h : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    conj (dirichletDensity f h z) = dirichletDensity h f z := by
  simp only [dirichletDensity, Complex.real_smul, map_mul, map_add,
    Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- The pointwise Dirichlet energy is the sum of the squared actual horizontal and vertical
coordinate derivatives, and hence is real and nonnegative. -/
lemma dirichletDensity_self (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity f f z =
      ((z.im ^ 2 * (‖coordinateDerivative f z 1‖ ^ 2 +
        ‖coordinateDerivative f z Complex.I‖ ^ 2) : ℝ) : ℂ) := by
  simp only [dirichletDensity, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

lemma dirichletDensity_self_re_nonneg (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    0 ≤ (dirichletDensity f f z).re := by
  rw [dirichletDensity_self, Complex.ofReal_re]
  positivity

end

end Erdos287.MaassPoincare
