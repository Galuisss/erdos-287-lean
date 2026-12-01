import Erdos287.HolomorphicPoincare.MixedGaussianModuli
import Erdos287.HolomorphicPoincare.GaussianBlockLimit

/-! Actual endpoint passage in every mixed Gaussian block and its complete modulus sum. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter MaassPoincare UpperHalfPlane
open scoped Topology

set_option backward.isDefEq.respectTransparency false

theorem reciprocalGaussianPeriodization_tendsto (q : ℕ) [NeZero q] (a : ℤ) (n : ℕ)
    {c : ℝ} (hc : c ≠ 0) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => ∑' k : ℤ,
      reciprocalBlock q a (gaussianLineKernel n c ε z.im) z.re k) (𝓝[>] 0)
      (𝓝 (∑' k : ℤ, reciprocalBlock q a (gaussianLineKernel n c 0 z.im) z.re k)) := by
  let f : ℝ → ℂ := gaussianLineKernel n c 0 z.im
  have hf := gaussianLineKernel_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  have hf' := gaussianLineDerivative_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  let bound : ℤ → ℝ := fun k => ∑ j ∈ Finset.range q, ‖f ((z.re + k) + (j : ℝ) / q)‖
  have hs (j : ℕ) : Summable (fun k : ℤ => ‖f ((z.re + k) + (j : ℝ) / q)‖) := by
    have hh := (sampling_norm_summable_and_tsum_le hf hf'
      (hasDerivAt_gaussianLineKernel n c 0 z.im_pos) (z.re + (j : ℝ) / q)).1
    apply hh.congr
    intro k
    congr 2
    ring
  have hbound : Summable bound := summable_sum (s := Finset.range q) (fun j _ => hs j)
  have hlim (k : ℤ) : Tendsto
      (fun ε : ℝ => reciprocalBlock q a (gaussianLineKernel n c ε z.im) z.re k)
      (𝓝[>] 0) (𝓝 (reciprocalBlock q a f z.re k)) := by
    unfold reciprocalBlock
    apply tendsto_finsetSum
    intro j hj
    exact tendsto_const_nhds.mul
      ((gaussianLineKernel_tendsto_zero_parameter n c z.im ((z.re + k) + (j : ℝ) / q)).mono_left nhdsWithin_le_nhds)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ℤ,
      ‖reciprocalBlock q a (gaussianLineKernel n c ε z.im) z.re k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro k
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_reciprocalPhase_le_one q a _)).trans
      (norm_gaussianLineKernel_le_zero n c hε.le z.im_pos _)
  exact tendsto_tsum_of_dominated_convergence hbound hlim hdom

theorem mixedGaussianModulusBlock_tendsto {u v : ℕ} (hu : 0 < u) (n : ℕ) (q : MixedModulus u v)
    (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => mixedGaussianModulusBlock hu n ε q z) (𝓝[>] 0)
      (𝓝 (mixedGaussianModulusBlock hu n 0 q z)) := by
  exact (reciprocalGaussianPeriodization_tendsto (v * q.val) (mixedReciprocalFrequency n q) n
    (mixedRealModulus_ne_zero hu q) z).const_mul _

def mixedGroupedGaussianSeries {u v : ℕ} (hu : 0 < u) (n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : MixedModulus u v, mixedGaussianModulusBlock hu n ε q z

theorem mixedGroupedGaussianSeries_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n : ℕ}
    (hn : 0 < n) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => mixedGroupedGaussianSeries (v := v) hu n ε z) (𝓝[>] 0)
      (𝓝 (mixedGroupedGaussianSeries (v := v) hu n 0 z)) := by
  let bound : MixedModulus u v → ℝ := fun q =>
    gaussianLineBudget n z.im * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2)
  have hs := ((summable_completionBudget_div_sq (N := 1) hn).comp_injective
    (mixedArithmeticModulus_injective (u := u) hv)).mul_left (gaussianLineBudget n z.im)
  have hbound : Summable bound := hs
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : MixedModulus u v,
      ‖mixedGaussianModulusBlock hu n ε q z‖ ≤ bound q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro q
    exact norm_mixedGaussianModulusBlock_le hu n hε.le z.im_pos q z le_rfl
  exact tendsto_tsum_of_dominated_convergence hbound (fun q => mixedGaussianModulusBlock_tendsto hu n q z) hdom

end
end Erdos287.HolomorphicPoincare
