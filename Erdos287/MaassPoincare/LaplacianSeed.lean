module

public import Erdos287.MaassPoincare.Smoothness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff Topology

noncomputable section

lemma phase_hasDerivAt (n : ℤ) (x : ℝ) :
    HasDerivAt (phase n) (phase n x * ((n : ℂ) * (2 * Real.pi * Complex.I))) x := by
  have hh := (((hasDerivAt_id (x : ℂ)).const_mul
    ((n : ℂ) * (2 * Real.pi * Complex.I))).cexp).comp_ofReal
  simpa only [mul_one, id_eq] using! hh

lemma iteratedDeriv_phase (k : ℕ) (n : ℤ) :
    iteratedDeriv k (phase n) = fun x =>
      ((n : ℂ) * (2 * Real.pi * Complex.I)) ^ k * phase n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, (phase_hasDerivAt n x).deriv]
    ring

/-- The actual second horizontal coordinate derivative on the upper half-plane. -/
def horizontalSecond (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  iteratedDeriv 2 (fun x : ℝ => f (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) z.re

/-- The actual second vertical coordinate derivative on the upper half-plane. -/
def verticalSecond (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  iteratedDeriv 2 (fun y : ℝ => f (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) z.im

/-- The genuine positive hyperbolic Laplacian `-y²(∂x²+∂y²)` in width-one cusp coordinates. -/
def hyperbolicLaplacian (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (-(z.im ^ 2) : ℝ) • (horizontalSecond f z + verticalSecond f z)

lemma horizontalSecond_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    horizontalSecond (seed n φ) z =
      φ z.im * (((n : ℂ) * (2 * Real.pi * Complex.I)) ^ 2 * phase n z.re) := by
  unfold horizontalSecond
  have he : (fun x : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) =
      fun x => φ z.im * phase n x := funext (seed_ofComplex_horocycle n φ z.im_pos)
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_phase]

lemma verticalSecond_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    verticalSecond (seed n φ) z = iteratedDeriv 2 φ z.im * phase n z.re := by
  unfold verticalSecond
  have he : (fun y : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) =ᶠ[𝓝 z.im]
      (fun y => φ y * phase n z.re) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    exact seed_ofComplex_horocycle n φ hy z.re
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_mul_const_field]

/-- The explicit seed-height operator induced by the hyperbolic Laplacian. -/
def laplacianHeight (n : ℤ) (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  (y ^ 2 : ℝ) • (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y - iteratedDeriv 2 φ y)

/-- Exact action of the actual hyperbolic Laplacian on every integral Fourier seed. -/
lemma hyperbolicLaplacian_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    hyperbolicLaplacian (seed n φ) z = seed n (laplacianHeight n φ) z := by
  rw [hyperbolicLaplacian, horizontalSecond_seed, verticalSecond_seed]
  change (-(z.im ^ 2) : ℝ) •
      (φ z.im * (((n : ℂ) * (2 * Real.pi * Complex.I)) ^ 2 * phase n z.re) +
        iteratedDeriv 2 φ z.im * phase n z.re) = laplacianHeight n φ z.im * phase n z.re
  simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

end

end Erdos287.MaassPoincare
