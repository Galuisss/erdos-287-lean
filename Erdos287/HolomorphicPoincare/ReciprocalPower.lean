module

public import Erdos287.HolomorphicPoincare.FourierExpansion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Absolute real-line integrability of the holomorphic geometric kernels, including weight two. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare
open scoped MatrixGroups ModularForm

lemma integrable_inv_add_sq {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (x ^ 2 + y ^ 2)⁻¹) := by
  have hh := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy.ne')).const_mul
    (y ^ 2)⁻¹
  convert hh using 1
  funext x
  field_simp
  ring

lemma norm_horocycle_sq (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(horocyclePoint x y hy : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, horocyclePoint, pow_two]

/-- The reciprocal automorphy denominator on a positive horizontal line is absolutely integrable
for every positive even weight, including the endpoint weight two. -/
theorem reciprocalPower_integrable {w : ℕ} (hw : 1 ≤ w) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (horocyclePoint x y hy : ℂ) ^ (-((2 * w : ℕ) : ℤ))) := by
  have hbase := (integrable_inv_add_sq hy).const_mul ((y ^ 2) ^ (w - 1))⁻¹
  apply hbase.mono'
  · have hz (t : ℝ) : (horocyclePoint t y hy : ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      change y = 0 at hh
      exact hy.ne' hh
    exact ((continuous_coe.comp (horocyclePoint_continuous hy)).zpow₀
      (-((2 * w : ℕ) : ℤ)) (fun t => Or.inl (hz t))).aestronglyMeasurable
  · filter_upwards [] with x
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, pow_mul, norm_horocycle_sq]
    have hQ : 0 < x ^ 2 + y ^ 2 := by positivity
    have hpow : (x ^ 2 + y ^ 2) ^ w =
        (x ^ 2 + y ^ 2) ^ (w - 1) * (x ^ 2 + y ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hw]
    have hlow : (y ^ 2) ^ (w - 1) * (x ^ 2 + y ^ 2) ≤ (x ^ 2 + y ^ 2) ^ w := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sq_nonneg y) (by nlinarith [sq_nonneg x]) _) hQ.le
    have hh := one_div_le_one_div_of_le (by positivity :
      0 < (y ^ 2) ^ (w - 1) * (x ^ 2 + y ^ 2)) hlow
    simpa only [one_div, mul_inv_rev, mul_comm] using hh

/-- The actual holomorphic Fourier kernel of a nontrivial Bruhat cell. -/
def geometricKernel (w n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) : ℂ :=
  seed n (scaledInversion c hc • horocyclePoint t y hy) *
    ((c : ℂ) * (horocyclePoint t y hy : ℂ)) ^ (-((2 * w : ℕ) : ℤ)) * phase (-m) t

theorem geometricKernel_integrable {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (geometricKernel w n m c hc hy) := by
  have hh := (reciprocalPower_integrable hw hy).norm.const_mul
    ‖(c : ℂ) ^ (-((2 * w : ℕ) : ℤ))‖
  have hz (t : ℝ) : (horocyclePoint t y hy : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    change y = 0 at hh
    exact hy.ne' hh
  apply hh.mono'
  · unfold geometricKernel
    exact (((seed_mdifferentiable n).continuous.comp
      ((continuous_const_smul _).comp (horocyclePoint_continuous hy))).mul
        (((continuous_const : Continuous (fun _ : ℝ => (c : ℂ))).mul (continuous_coe.comp (horocyclePoint_continuous hy))).zpow₀ (-((2 * w : ℕ) : ℤ))
          (fun t => Or.inl (mul_ne_zero (by change (c : ℂ) ≠ 0; exact_mod_cast hc) (hz t))))).mul
            (phase_continuous _)|>.aestronglyMeasurable
  · filter_upwards [] with t
    simp only [geometricKernel, norm_mul, norm_phase, mul_one, mul_zpow, norm_mul]
    have hn := norm_seed_le_one n (scaledInversion c hc • horocyclePoint t y hy)
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn

end

end Erdos287.HolomorphicPoincare
