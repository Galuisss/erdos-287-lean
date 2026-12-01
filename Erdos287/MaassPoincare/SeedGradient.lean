module

public import Erdos287.MaassPoincare.DirichletDensity
public import Erdos287.MaassPoincare.HeightEnergy

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff ComplexConjugate Topology

lemma seed_coordinate_contDiffAt (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    ContDiffAt ℝ ∞ (fun w => seed n φ (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  simpa only [one_smul] using seed_action_contDiffAt n hφ 1 z.im_pos

lemma coordinateDerivative_seed_one (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    coordinateDerivative (seed n φ) z 1 =
      φ z.im * (phase n z.re * ((n : ℂ) * (2 * Real.pi * Complex.I))) := by
  have hs := (seed_coordinate_contDiffAt n hφ z).differentiableAt (by simp)
  rw [coordinateDerivative, ← horizontal_deriv_eq_fderiv hs]
  change deriv (fun x : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) z.re = _
  have he : (fun x : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) =
      fun x => φ z.im * phase n x := funext (seed_ofComplex_horocycle n φ z.im_pos)
  rw [he]
  exact ((phase_hasDerivAt n z.re).const_mul _).deriv

lemma coordinateDerivative_seed_I (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    coordinateDerivative (seed n φ) z Complex.I = deriv φ z.im * phase n z.re := by
  have hs := (seed_coordinate_contDiffAt n hφ z).differentiableAt (by simp)
  rw [coordinateDerivative, ← vertical_deriv_eq_fderiv hs]
  change deriv (fun y : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) z.im = _
  have he : (fun y : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) =ᶠ[𝓝 z.im]
      (fun y => φ y * phase n z.re) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    exact seed_ofComplex_horocycle n φ hy z.re
  rw [he.deriv_eq]
  exact ((hφ.differentiable (by simp) z.im).hasDerivAt.mul_const _).deriv

lemma phase_mul_conj (n : ℤ) (x : ℝ) : phase n x * conj (phase n x) = 1 := by
  rw [phase_conj, phase_mul]
  simp [phase]

/-- The actual hyperbolic Dirichlet density of two equal-frequency seeds, with its horizontal
phase evaluated exactly. -/
lemma dirichletDensity_seed (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (z : UpperHalfPlane) :
    dirichletDensity (seed n φ) (seed n ψ) z =
      (z.im ^ 2 : ℝ) •
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ z.im) * conj (ψ z.im) +
          deriv φ z.im * conj (deriv ψ z.im)) := by
  rw [dirichletDensity, coordinateDerivative_seed_one n hφ, coordinateDerivative_seed_one n hψ,
    coordinateDerivative_seed_I n hφ, coordinateDerivative_seed_I n hψ]
  congr 1
  have he := phase_mul_conj n z.re
  have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp only [map_mul, Complex.real_smul, map_intCast, h2, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  calc
    _ = (-(n : ℂ) ^ 2 * (2 * Real.pi) ^ 2 * Complex.I ^ 2 *
        (φ z.im * conj (ψ z.im)) + deriv φ z.im * conj (deriv ψ z.im)) *
        (phase n z.re * conj (phase n z.re)) := by ring
    _ = _ := by rw [he, Complex.I_sq]; ring

end Erdos287.MaassPoincare
