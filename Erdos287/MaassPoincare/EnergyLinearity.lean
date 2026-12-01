module

public import Erdos287.MaassPoincare.SurfaceGreen

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff

lemma coordinateDerivative_add {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) (z : UpperHalfPlane) :
    coordinateDerivative (f + h) z = coordinateDerivative f z + coordinateDerivative h z := by
  exact fderiv_add ((hf z).differentiableAt (by simp)) ((hh z).differentiableAt (by simp))

lemma coordinateDerivative_smul {f : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (c : ℂ) (z : UpperHalfPlane) :
    coordinateDerivative (c • f) z = c • coordinateDerivative f z := by
  exact ((hf z).differentiableAt (by simp)).hasFDerivAt.const_smul c |>.fderiv

lemma dirichletDensity_add {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (f + h) F z = dirichletDensity f F z + dirichletDensity h F z := by
  simp only [dirichletDensity, coordinateDerivative_add hf hh, add_apply, add_mul, smul_add]
  abel

lemma dirichletDensity_smul {f : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (c : ℂ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (c • f) F z = c • dirichletDensity f F z := by
  rw [dirichletDensity, coordinateDerivative_smul hf c]
  simp only [smul_apply, smul_eq_mul, Complex.real_smul, dirichletDensity]
  ring

@[simp] lemma dirichletDensity_zero_left (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity 0 F z = 0 := by
  simp only [dirichletDensity, coordinateDerivative_zero, zero_apply, zero_mul, zero_add, smul_zero]

end Erdos287.MaassPoincare
