module

public import Erdos287.HolomorphicPoincare.ReciprocalFourier
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Absolutely convergent exponential expansion of the true horizontal holomorphic kernel. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare
open scoped Topology

def reciprocalExponentialTerm (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y) (m : ℝ)
    (j : ℕ) (t : ℝ) : ℂ :=
  (a ^ j / (j.factorial : ℂ)) * (horocyclePoint t y hy : ℂ) ^ (-((k + j : ℕ) : ℤ)) *
    Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)

lemma reciprocalExponentialTerm_continuous (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y)
    (m : ℝ) (j : ℕ) : Continuous (reciprocalExponentialTerm k a hy m j) := by
  have hz (t : ℝ) : (horocyclePoint t y hy : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    change y = 0 at hh
    exact hy.ne' hh
  apply Continuous.mul
  · exact continuous_const.mul
      ((continuous_coe.comp (horocyclePoint_continuous hy)).zpow₀ _ (fun t => Or.inl (hz t)))
  · fun_prop

lemma norm_reciprocalExponentialTerm_le (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y)
    (m : ℝ) (j : ℕ) (t : ℝ) :
    ‖reciprocalExponentialTerm k a hy m j t‖ ≤
      ((‖a‖ / y) ^ j / (j.factorial : ℝ)) *
        ‖(horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))‖ := by
  have hn := Complex.im_le_norm (horocyclePoint t y hy : ℂ)
  change y ≤ ‖(horocyclePoint t y hy : ℂ)‖ at hn
  have hz : 0 < ‖(horocyclePoint t y hy : ℂ)‖ := hy.trans_le hn
  have hphi : ‖Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp only [reciprocalExponentialTerm, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
    hphi, mul_one, zpow_neg, zpow_natCast, norm_inv, norm_pow, pow_add, mul_inv_rev, div_pow]
  have hi : (‖(horocyclePoint t y hy : ℂ)‖ ^ j)⁻¹ ≤ (y ^ j)⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (pow_pos hy j) (pow_le_pow_left₀ hy.le hn j)
  have hh := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (‖a‖ ^ j / (j.factorial : ℝ)) *
      (‖(horocyclePoint t y hy : ℂ)‖ ^ k)⁻¹ by positivity)
  convert hh using 1 <;> ring

lemma reciprocalExponentialTerm_integrable {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y : ℝ} (hy : 0 < y) (m : ℝ) (j : ℕ) :
    Integrable (reciprocalExponentialTerm k a hy m j) := by
  apply ((reciprocalPower_nat_integrable hk hy).norm.const_mul
    ((‖a‖ / y) ^ j / (j.factorial : ℝ))).mono'
  · exact (reciprocalExponentialTerm_continuous k a hy m j).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_reciprocalExponentialTerm_le k a hy m j)

lemma summable_integral_norm_reciprocalExponentialTerm {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y : ℝ} (hy : 0 < y) (m : ℝ) :
    Summable (fun j : ℕ => ∫ t : ℝ, ‖reciprocalExponentialTerm k a hy m j t‖) := by
  have hs := (NormedSpace.expSeries_div_summable (‖a‖ / y)).mul_right
    (∫ t : ℝ, ‖(horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))‖)
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro j
  calc
    _ ≤ ∫ t : ℝ, ((‖a‖ / y) ^ j / (j.factorial : ℝ)) *
        ‖(horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))‖ := by
      exact integral_mono (reciprocalExponentialTerm_integrable hk a hy m j).norm
        ((reciprocalPower_nat_integrable hk hy).norm.const_mul _)
        (norm_reciprocalExponentialTerm_le k a hy m j)
    _ = _ := integral_const_mul _ _

lemma tsum_reciprocalExponentialTerm (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y)
    (m t : ℝ) :
    (∑' j : ℕ, reciprocalExponentialTerm k a hy m j t) =
      Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
        (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (a / (horocyclePoint t y hy : ℂ))).mul_right
    ((horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
      Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  have he (j : ℕ) :
      (a / (horocyclePoint t y hy : ℂ)) ^ j / (j.factorial : ℂ) *
        ((horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
        reciprocalExponentialTerm k a hy m j t := by
    simp only [reciprocalExponentialTerm, div_pow, zpow_neg, zpow_natCast, pow_add,
      div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [he] at hs
  exact hs.tsum_eq.trans (by ring)

/-- The actual complete exponential kernel is the absolutely integrated reciprocal-power series.
The formula includes every integer exponent at the endpoint weight two. -/
theorem integral_exponential_reciprocal_kernel {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    (∫ t : ℝ, Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
        Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
      ∑' j : ℕ, (a ^ j / (j.factorial : ℂ)) *
        (((-2 * Real.pi * Complex.I) ^ (k + j) / ((k + j - 1).factorial : ℂ)) *
          (m : ℂ) ^ (k + j - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m)) := by
  simp_rw [← tsum_reciprocalExponentialTerm k a hy m]
  rw [← integral_tsum_of_summable_integral_norm
    (fun j => reciprocalExponentialTerm_integrable hk a hy m j)
    (summable_integral_norm_reciprocalExponentialTerm hk a hy m)]
  apply tsum_congr
  intro j
  have he : reciprocalExponentialTerm k a hy m j = fun t : ℝ => (a ^ j / (j.factorial : ℂ)) *
      (Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
        (horocyclePoint t y hy : ℂ) ^ (-((k + j : ℕ) : ℤ))) := by
    funext t
    unfold reciprocalExponentialTerm
    ring
  rw [he, integral_const_mul, integral_reciprocalPower_fourier (by omega : 2 ≤ k + j) hy hm]

end

end Erdos287.HolomorphicPoincare
