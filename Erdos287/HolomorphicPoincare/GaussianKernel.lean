module

public import Erdos287.HolomorphicPoincare.GaussianConvergence
public import Erdos287.HolomorphicPoincare.KernelEvaluation
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! The exact real-line Gaussian Bruhat kernel and its actual derivative. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

def linePoint (y t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I

lemma linePoint_eq_horocycle {y : ℝ} (hy : 0 < y) (t : ℝ) :
    linePoint y t = (horocyclePoint t y hy : ℂ) := by
  apply Complex.ext <;> simp [linePoint, horocyclePoint]

lemma linePoint_ne_zero {y : ℝ} (hy : 0 < y) (t : ℝ) : linePoint y t ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.zero_im] at hh
  exact hy.ne' hh

def lineParameter (n : ℕ) (c : ℝ) : ℂ := -2 * Real.pi * Complex.I * n / (c : ℂ) ^ 2

def holomorphicLineKernel (n : ℕ) (c y t : ℝ) : ℂ :=
  Complex.exp (lineParameter n c / linePoint y t) * linePoint y t ^ (-(2 : ℤ))

def gaussianLineKernel (n : ℕ) (c ε y t : ℝ) : ℂ :=
  holomorphicLineKernel n c y t * (Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) : ℂ)

def gaussianLineDerivative (n : ℕ) (c ε y t : ℝ) : ℂ :=
  Complex.exp (lineParameter n c / linePoint y t) *
    (Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) : ℂ) *
      (-lineParameter n c * linePoint y t ^ (-(4 : ℤ)) -
        2 * linePoint y t ^ (-(3 : ℤ)) -
          ((2 * (ε * c ^ 2 / y) * t : ℝ) : ℂ) * linePoint y t ^ (-(2 : ℤ)))

lemma lineExp_eq_seed (n : ℕ) {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (t : ℝ) :
    Complex.exp (lineParameter n c / linePoint y t) =
      seed n (scaledInversion c hc • horocyclePoint t y hy) := by
  unfold seed
  rw [scaledInversion_coe, ← linePoint_eq_horocycle hy]
  congr 1
  unfold lineParameter
  ring

lemma norm_lineExp_le_one (n : ℕ) {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (t : ℝ) :
    ‖Complex.exp (lineParameter n c / linePoint y t)‖ ≤ 1 := by
  rw [lineExp_eq_seed n hc hy]
  exact norm_seed_le_one n _

lemma hasDerivAt_holomorphicLineKernel (n : ℕ) (c : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (holomorphicLineKernel n c y)
      (Complex.exp (lineParameter n c / linePoint y t) *
        (-lineParameter n c * linePoint y t ^ (-(4 : ℤ)) - 2 * linePoint y t ^ (-(3 : ℤ)))) t := by
  have hz := linePoint_ne_zero hy t
  have hZ := (hasDerivAt_id (t : ℂ)).add_const ((y : ℂ) * Complex.I)
  have hE := ((hasDerivAt_const (t : ℂ) (lineParameter n c)).div hZ hz).cexp
  have hP := (hasDerivAt_zpow (-2) (linePoint y t) (Or.inl hz)).comp (t : ℂ) hZ
  have hh := (hE.mul hP).comp_ofReal
  convert hh using 1
  · rfl
  · dsimp only [linePoint, Pi.div_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    norm_num only
    simp only [zpow_neg, zpow_ofNat]
    have hz' : (t : ℂ) + (y : ℂ) * Complex.I ≠ 0 := hz
    field_simp
    ring

/-- The regularized line kernel is differentiated as a real smooth function; its height factor
is kept explicitly through its genuine Gaussian derivative. -/
theorem hasDerivAt_gaussianLineKernel (n : ℕ) (c ε : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (gaussianLineKernel n c ε y) (gaussianLineDerivative n c ε y t) t := by
  have hG : HasDerivAt (fun u : ℝ => Real.exp (-(ε * c ^ 2 / y) * (u ^ 2 + y ^ 2)))
      ((-2 * (ε * c ^ 2 / y) * t) * Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2))) t := by
    have hh := (((hasDerivAt_id t).pow 2).add_const (y ^ 2)).const_mul (-(ε * c ^ 2 / y)) |>.exp
    convert hh using 1 <;> simp <;> ring
  have hh := (hasDerivAt_holomorphicLineKernel n c hy t).mul hG.ofReal_comp
  convert hh using 1
  · rfl
  · simp only [gaussianLineDerivative, holomorphicLineKernel, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

end

end Erdos287.HolomorphicPoincare
