import Erdos287.HolomorphicPoincare.GaussianEndpoint
import Erdos287.HolomorphicPoincare.ShiftedLine

/-! Holomorphicity of the genuine weight-two endpoint via its actual unregularized line blocks. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set
open scoped Manifold Topology

lemma gaussianModulusBlock_zero_eq {N : ℕ} (n : ℕ) (q : Modulus N) (z : UpperHalfPlane) :
    gaussianModulusBlock n 0 q z = (1 / (q.val : ℂ) ^ 2) *
      ∑ j ∈ Finset.range q.val, Kloosterman.reciprocalPhase q.val n (j : ZMod q.val) *
        shiftedLineSeries n q.val ((j : ℝ) / q.val) z := by
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hterm (j : ℕ) (k : ℤ) :
      gaussianLineKernel n q.val 0 z.im ((z.re + k) + (j : ℝ) / q.val) =
        shiftedLineKernel n q.val ((j : ℝ) / q.val) k z := by
    rw [shiftedLineKernel_eq]
    simp [gaussianLineKernel]
  unfold gaussianModulusBlock reciprocalBlock
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun (j : ℕ) _ =>
    (shiftedLineKernel_summable n hc ((j : ℝ) / q.val) z).mul_left
      (Kloosterman.reciprocalPhase q.val n (j : ZMod q.val)))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact tsum_mul_left

lemma gaussianModulusBlock_zero_mdifferentiable {N : ℕ} (n : ℕ) (q : Modulus N) :
    MDiff (gaussianModulusBlock n 0 q) := by
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  let F : ℕ → UpperHalfPlane → ℂ := fun j z =>
    Kloosterman.reciprocalPhase q.val n (j : ZMod q.val) *
      shiftedLineSeries n q.val ((j : ℝ) / q.val) z
  have hsum : MDiff (∑ j ∈ Finset.range q.val, F j) :=
    MDifferentiable.sum (fun j _ => mdifferentiable_const.mul
      (shiftedLineSeries_mdifferentiable n hc ((j : ℝ) / q.val)))
  have hh := mdifferentiable_const.mul hsum (p := fun _ => 1 / (q.val : ℂ) ^ 2)
  convert hh using 1
  funext z
  rw [gaussianModulusBlock_zero_eq]
  simp only [Pi.mul_apply, Finset.sum_apply, F]

theorem endpointModulus_tendstoLocallyUniformly {N n : ℕ} (hn : 0 < n) :
    TendstoLocallyUniformly
      (fun J : Finset (Modulus N) => fun z => ∑ q ∈ J, gaussianModulusBlock n 0 q z)
      (fun z => ∑' q : Modulus N, gaussianModulusBlock n 0 q z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  have hh := (gaussianModulus_tendstoUniformlyOn (N := N) hn hb).comp
    (fun z : UpperHalfPlane => ((0 : ℝ), z))
  exact hh.mono (fun z hz => ⟨le_rfl, (hKb hz).2⟩)

/-- The ε-limit is genuinely holomorphic: its unregularized integer blocks are holomorphic and
both infinite layers converge locally uniformly. -/
theorem weightTwoFunction_mdifferentiable {N n : ℕ} (hn : 0 < n) :
    MDiff (weightTwoFunction N n) := by
  have hh : TendstoLocallyUniformlyOn
      (fun J : Finset (Modulus N) => ↑ₕ(fun z => ∑ q ∈ J, gaussianModulusBlock n 0 q z))
      (↑ₕ(fun z => ∑' q : Modulus N, gaussianModulusBlock n 0 q z)) atTop
        {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact endpointModulus_tendstoLocallyUniformly hn
    · exact fun _ _ => Set.mem_univ _
  have hsum : MDiff (fun z => ∑' q : Modulus N, gaussianModulusBlock n 0 q z) := by
    rw [mdifferentiable_iff]
    apply hh.differentiableOn _ isOpen_upperHalfPlaneSet
    apply Eventually.of_forall
    intro J
    apply DifferentiableOn.fun_sum
    intro q hq
    exact mdifferentiable_iff.mp (gaussianModulusBlock_zero_mdifferentiable n q)
  have hfn : weightTwoFunction N n = fun z => seed n z +
      ∑' q : Modulus N, gaussianModulusBlock n 0 q z := by
    funext z
    simp [weightTwoFunction, groupedGaussianSeries]
  rw [hfn]
  exact (seed_mdifferentiable n).add hsum

end

end Erdos287.HolomorphicPoincare
