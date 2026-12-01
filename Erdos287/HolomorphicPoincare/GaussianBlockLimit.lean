import Erdos287.HolomorphicPoincare.GaussianModuli

/-! Passage to the genuine weight-two endpoint in every arithmetic block and in the full modulus sum. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter MaassPoincare UpperHalfPlane
open scoped Topology

lemma norm_reciprocalPhase_le_one (q : ℕ) [NeZero q] (n : ℤ) (u : ZMod q) :
    ‖Kloosterman.reciprocalPhase q n u‖ ≤ 1 := by
  classical
  by_cases hu : IsUnit u
  · simp only [Kloosterman.reciprocalPhase, if_pos hu, Kloosterman.stdAddChar_norm, le_refl]
  · simp [Kloosterman.reciprocalPhase, hu]

lemma norm_gaussianLineKernel_le_zero (n : ℕ) (c : ℝ) {ε y : ℝ} (hε : 0 ≤ ε)
    (hy : 0 < y) (t : ℝ) :
    ‖gaussianLineKernel n c ε y t‖ ≤ ‖gaussianLineKernel n c 0 y t‖ := by
  have hα : 0 ≤ ε * c ^ 2 / y := by positivity
  have he : Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  simp only [gaussianLineKernel, zero_mul, zero_div, neg_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) he

lemma gaussianLineKernel_tendsto_zero_parameter (n : ℕ) (c y t : ℝ) :
    Tendsto (fun ε : ℝ => gaussianLineKernel n c ε y t) (𝓝 0)
      (𝓝 (gaussianLineKernel n c 0 y t)) := by
  have hh : Continuous (fun ε : ℝ => gaussianLineKernel n c ε y t) := by
    unfold gaussianLineKernel
    fun_prop
  exact hh.continuousAt.tendsto

theorem gaussianModulusBlock_tendsto {N : ℕ} (n : ℕ) (q : Modulus N) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => gaussianModulusBlock n ε q z) (𝓝[>] 0)
      (𝓝 (gaussianModulusBlock n 0 q z)) := by
  let f : ℝ → ℂ := gaussianLineKernel n q.val 0 z.im
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hf := gaussianLineKernel_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  have hf' := gaussianLineDerivative_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  let bound : ℤ → ℝ := fun k => ∑ j ∈ Finset.range q.val,
    ‖f ((z.re + k) + (j : ℝ) / q.val)‖
  have hs (j : ℕ) : Summable (fun k : ℤ => ‖f ((z.re + k) + (j : ℝ) / q.val)‖) := by
    have hh := (sampling_norm_summable_and_tsum_le hf hf'
      (hasDerivAt_gaussianLineKernel n q.val 0 z.im_pos) (z.re + (j : ℝ) / q.val)).1
    apply hh.congr
    intro k
    congr 2
    ring
  have hbound : Summable bound := summable_sum (s := Finset.range q.val) (fun j _ => hs j)
  have hlim (k : ℤ) :
      Tendsto (fun ε : ℝ => reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k)
        (𝓝[>] 0) (𝓝 (reciprocalBlock q.val n f z.re k)) := by
    unfold reciprocalBlock
    apply tendsto_finsetSum
    intro j hj
    exact tendsto_const_nhds.mul
      ((gaussianLineKernel_tendsto_zero_parameter n q.val z.im
        ((z.re + k) + (j : ℝ) / q.val)).mono_left nhdsWithin_le_nhds)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ℤ,
      ‖reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro k
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_reciprocalPhase_le_one q.val n _)).trans
      (norm_gaussianLineKernel_le_zero n q.val hε.le z.im_pos _)
  have hh := tendsto_tsum_of_dominated_convergence hbound hlim hdom
  exact tendsto_const_nhds.mul hh

/-- The complete grouped Gaussian series has the actual weight-two endpoint as its pointwise limit. -/
theorem groupedGaussianSeries_tendsto {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => groupedGaussianSeries N n ε z) (𝓝[>] 0)
      (𝓝 (groupedGaussianSeries N n 0 z)) := by
  have hs := (summable_completionBudget_div_sq (N := N) hn).mul_left
    (gaussianLineBudget n z.im)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : Modulus N,
      ‖gaussianModulusBlock n ε q z‖ ≤
        gaussianLineBudget n z.im * (completionBudget q.val n / (q.val : ℝ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fun q => norm_gaussianModulusBlock_le n hε.le z.im_pos q z le_rfl
  have hh := tendsto_tsum_of_dominated_convergence hs (fun q => gaussianModulusBlock_tendsto n q z) hdom
  have hidentity : Continuous (fun ε : ℝ => seed n z * (Real.exp (-ε / z.im) : ℂ)) := by fun_prop
  exact (hidentity.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add hh

end

end Erdos287.HolomorphicPoincare
