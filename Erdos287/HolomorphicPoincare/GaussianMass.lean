module

public import Erdos287.HolomorphicPoincare.GaussianBounds

/-! Uniform `L¹` budgets for the actual regularized weight-two line kernel and its derivative. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma gaussianLineKernel_integrable (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) : Integrable (gaussianLineKernel n c ε y) := by
  apply (integrable_inv_add_sq hy).mono'
  · have hh : Continuous (gaussianLineKernel n c ε y) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gaussianLineKernel n c ε hy t).continuousAt
    exact hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_gaussianLineKernel_le n hc hε hy)

lemma gaussianLineDerivative_integrable (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) : Integrable (gaussianLineDerivative n c ε y) := by
  apply ((integrable_inv_add_sq hy).const_mul (‖lineParameter n c‖ / y ^ 2 + 3 / y)).mono'
  · have hh : Continuous (gaussianLineDerivative n c ε y) := by
      have hz : ∀ t : ℝ, (t : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun t => linePoint_ne_zero hy t
      unfold gaussianLineDerivative linePoint
      fun_prop (disch := aesop)
    exact hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_gaussianLineDerivative_le n hc hε hy)

lemma integral_norm_gaussianLineKernel_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) :
    (∫ t : ℝ, ‖gaussianLineKernel n c ε y t‖) ≤ Real.pi / y := by
  apply (integral_mono (gaussianLineKernel_integrable n hc hε hy).norm
    (integrable_inv_add_sq hy) (norm_gaussianLineKernel_le n hc hε hy)).trans_eq
  exact integral_inv_add_sq hy

lemma integral_norm_gaussianLineDerivative_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) :
    (∫ t : ℝ, ‖gaussianLineDerivative n c ε y t‖) ≤
      (‖lineParameter n c‖ / y ^ 2 + 3 / y) * (Real.pi / y) := by
  apply (integral_mono (gaussianLineDerivative_integrable n hc hε hy).norm
    ((integrable_inv_add_sq hy).const_mul _) (norm_gaussianLineDerivative_le n hc hε hy)).trans_eq
  rw [integral_const_mul, integral_inv_add_sq hy]

lemma norm_lineParameter_le (n : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    ‖lineParameter n c‖ ≤ 2 * Real.pi * n := by
  have hc0 : 0 < c := by linarith
  have he : ‖lineParameter n c‖ = (2 * Real.pi * n) / c ^ 2 := by
    simp [lineParameter, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hc0]
  rw [he]
  exact div_le_self (by positivity) (by nlinarith)

def gaussianLineBudget (n : ℕ) (b : ℝ) : ℝ :=
  Real.pi / b + 2 * ((2 * Real.pi * n / b ^ 2 + 3 / b) * (Real.pi / b))

/-- One uniform budget controls every regularization parameter and all positive integral moduli
throughout any fixed lower-height strip. -/
theorem gaussianLine_mass_budget (n : ℕ) {c ε b y : ℝ} (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (hb : 0 < b) (hby : b ≤ y) :
    (∫ t : ℝ, ‖gaussianLineKernel n c ε y t‖) +
      2 * (∫ t : ℝ, ‖gaussianLineDerivative n c ε y t‖) ≤ gaussianLineBudget n b := by
  have hy : 0 < y := hb.trans_le hby
  have hc0 : c ≠ 0 := by linarith
  have hπ : Real.pi / y ≤ Real.pi / b := div_le_div_of_nonneg_left Real.pi_pos.le hb hby
  have hparam : ‖lineParameter n c‖ / y ^ 2 + 3 / y ≤
      2 * Real.pi * n / b ^ 2 + 3 / b := by
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (norm_lineParameter_le n hc) (sq_nonneg y)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb)
          (pow_le_pow_left₀ hb.le hby 2))
    · exact div_le_div_of_nonneg_left (by norm_num) hb hby
  apply add_le_add
  · exact (integral_norm_gaussianLineKernel_le n hc0 hε hy).trans hπ
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (integral_norm_gaussianLineDerivative_le n hc0 hε hy).trans
      (mul_le_mul hparam hπ (by positivity) (by positivity))

end

end Erdos287.HolomorphicPoincare
