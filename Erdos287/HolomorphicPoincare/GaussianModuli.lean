import Erdos287.HolomorphicPoincare.GaussianMass
import Erdos287.HolomorphicPoincare.CompletionSeries

/-! Uniform all-modulus convergence of the actual weight-two Gaussian arithmetic blocks. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory MaassPoincare UpperHalfPlane Filter Set

def gaussianModulusBlock {N : ℕ} (n : ℕ) (ε : ℝ) (q : Modulus N) (z : UpperHalfPlane) : ℂ :=
  (1 / (q.val : ℂ) ^ 2) * ∑' k : ℤ,
    reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k

/-- The complete arithmetic block has one majorant for all `ε ≥ 0`, including the genuine
holomorphic endpoint, and throughout the full lower-height strip. -/
theorem norm_gaussianModulusBlock_le {N : ℕ} (n : ℕ) {ε b : ℝ} (hε : 0 ≤ ε)
    (hb : 0 < b) (q : Modulus N) (z : UpperHalfPlane) (hz : b ≤ z.im) :
    ‖gaussianModulusBlock n ε q z‖ ≤
      gaussianLineBudget n b * (completionBudget q.val n / (q.val : ℝ) ^ 2) := by
  have hc : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hc0 : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hh := (reciprocalBlock_summable_norm_and_bound q.val n
    (gaussianLineKernel_integrable n hc0 hε z.im_pos)
    (gaussianLineDerivative_integrable n hc0 hε z.im_pos)
    (hasDerivAt_gaussianLineKernel n q.val ε z.im_pos) z.re).2
  have hmass := gaussianLine_mass_budget n hc hε hb hz
  rw [gaussianModulusBlock, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.val : ℝ) ^ 2) * (completionBudget q.val n *
        ((∫ t : ℝ, ‖gaussianLineKernel n q.val ε z.im t‖) +
          2 * ∫ t : ℝ, ‖gaussianLineDerivative n q.val ε z.im t‖)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (1 / (q.val : ℝ) ^ 2) * (completionBudget q.val n * gaussianLineBudget n b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass (completionBudget_nonneg q.val n)) (by positivity)
    _ = _ := by ring

theorem summable_norm_gaussianModulusBlock {N n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (z : UpperHalfPlane) :
    Summable (fun q : Modulus N => ‖gaussianModulusBlock n ε q z‖) := by
  apply ((summable_completionBudget_div_sq (N := N) hn).mul_left
    (gaussianLineBudget n z.im)).of_nonneg_of_le (fun _ => norm_nonneg _)
  exact fun q => norm_gaussianModulusBlock_le n hε z.im_pos q z le_rfl

/-- Modulus summation is uniform simultaneously in the regularization parameter and in every
positive lower-height strip. -/
theorem gaussianModulus_tendstoUniformlyOn {N n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    TendstoUniformlyOn
      (fun s : Finset (Modulus N) => fun p : ℝ × UpperHalfPlane =>
        ∑ q ∈ s, gaussianModulusBlock n p.1 q p.2)
      (fun p : ℝ × UpperHalfPlane => ∑' q : Modulus N, gaussianModulusBlock n p.1 q p.2)
      atTop {p | 0 ≤ p.1 ∧ b ≤ p.2.im} := by
  apply tendstoUniformlyOn_tsum (hu :=
    (summable_completionBudget_div_sq (N := N) hn).mul_left (gaussianLineBudget n b))
  intro q p hp
  exact norm_gaussianModulusBlock_le n hp.1 hb q p.2 hp.2

def groupedGaussianSeries (N n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  seed n z * (Real.exp (-ε / z.im) : ℂ) +
    ∑' q : Modulus N, gaussianModulusBlock n ε q z

end

end Erdos287.HolomorphicPoincare
