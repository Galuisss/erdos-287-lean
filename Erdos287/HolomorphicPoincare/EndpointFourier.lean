import Erdos287.HolomorphicPoincare.EndpointBlockFourier
import Erdos287.HolomorphicPoincare.NonpositiveModes

/-! Complete horizontal Fourier expansion of the actual weight-two endpoint. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare

lemma summable_integral_norm_endpointBlock {N n : ℕ} (hn : 0 < n) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun q : Modulus N => ∫ x in Ioc (0 : ℝ) 1,
      ‖gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x‖) := by
  apply ((summable_completionBudget_div_sq (N := N) hn).mul_left
    (gaussianLineBudget n y)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc := (((gaussianModulusBlock_zero_mdifferentiable n q).continuous.comp
    (horocyclePoint_continuous hy)).mul (phase_continuous (-m))).norm
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1,
        gaussianLineBudget n y * (completionBudget q.val n / (q.val : ℝ) ^ 2) := by
      apply setIntegral_mono_on hc.integrableOn_Ioc (integrable_const _) measurableSet_Ioc
      intro x hx
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, norm_phase, mul_one]
      exact norm_gaussianModulusBlock_le n (le_refl (0 : ℝ)) hy q _ (by simp)
    _ = _ := by simp

theorem fourierCoefficient_weightTwoFunction_geometric {N n : ℕ} (hn : 0 < n) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (weightTwoFunction N n) m hy =
      (if m = (n : ℤ) then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0) +
      ∑' q : Modulus N, kloostermanSum q.val m n *
        ∫ t : ℝ, geometricKernel 1 n m (q.val : ℝ)
          (by exact_mod_cast NeZero.ne q.val) hy t := by
  letI : Countable (Modulus N) := by unfold Modulus; infer_instance
  have hi (q : Modulus N) : IntegrableOn
      (fun x => gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x)
      (Ioc (0 : ℝ) 1) :=
    (((gaussianModulusBlock_zero_mdifferentiable n q).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _)).integrableOn_Ioc
  have hs := integral_tsum_of_summable_integral_norm hi
    (summable_integral_norm_endpointBlock hn m hy)
  have hsum : IntegrableOn (fun x => ∑' q : Modulus N,
      gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x)
      (Ioc (0 : ℝ) 1) := by
    have hh : IntegrableOn (fun x : ℝ =>
        (weightTwoFunction N n (horocyclePoint x y hy) - seed n (horocyclePoint x y hy)) *
          phase (-m) x) (Ioc (0 : ℝ) 1) volume :=
      ((((weightTwoFunction_mdifferentiable (N := N) hn).continuous.sub
      (seed_mdifferentiable n).continuous).comp
        (horocyclePoint_continuous hy)).mul (phase_continuous (-m))).integrableOn_Ioc
    convert hh using 1
    funext x
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, weightTwoFunction,
      groupedGaussianSeries, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
      mul_one, add_sub_cancel_left, tsum_mul_right]
  have hseed : IntegrableOn (fun x => seed n (horocyclePoint x y hy) * phase (-m) x)
      (Ioc (0 : ℝ) 1) :=
    (((seed_mdifferentiable n).continuous.comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  have he (x : ℝ) : weightTwoFunction N n (horocyclePoint x y hy) * phase (-m) x =
      seed n (horocyclePoint x y hy) * phase (-m) x + ∑' q : Modulus N,
        gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x := by
    simp only [weightTwoFunction, groupedGaussianSeries, neg_zero, zero_div, Real.exp_zero,
      Complex.ofReal_one, mul_one, add_mul, tsum_mul_right]
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_congr_ae (Filter.Eventually.of_forall he), integral_add hseed hsum, ← hs]
  congr 1
  · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp_rw [seed_eq_maass]
    exact integral_seed_phase n m _ hy
  · apply tsum_congr
    intro q
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fourierCoefficient_gaussianModulusBlock_zero n q m hy

lemma integral_geometricKernel_nonpositive {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (hm : m ≤ 0) :
    (∫ t : ℝ, geometricKernel w n m c hc hy t) = 0 := by
  simp_rw [geometricKernel_eq_exponential]
  rw [integral_const_mul,
    integral_exponential_reciprocal_nonpositive (by omega : 2 ≤ 2 * w) _ hy
      (by exact_mod_cast hm), mul_zero]

/-- Zero and negative modes of the actual endpoint vanish. -/
theorem fourierCoefficient_weightTwoFunction_nonpositive {N n : ℕ} (hn : 0 < n)
    (m : ℤ) {y : ℝ} (hy : 0 < y) (hm : m ≤ 0) :
    fourierCoefficient (weightTwoFunction N n) m hy = 0 := by
  rw [fourierCoefficient_weightTwoFunction_geometric hn m hy]
  have hmn : m ≠ (n : ℤ) := by omega
  simp only [hmn, ite_false, zero_add,
    integral_geometricKernel_nonpositive (by decide : 1 ≤ 1) n m _ hy hm, mul_zero, tsum_zero]

/-- All positive modes have the same convergent native `J₁` trace as the high-weight branch. -/
theorem fourierCoefficient_weightTwoFunction_bessel_trace {N n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (weightTwoFunction N n) m hy =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) * weightTwoCoefficient N n m := by
  classical
  rw [fourierCoefficient_weightTwoFunction_geometric hn m hy, weightTwoCoefficient,
    if_neg (Nat.ne_of_gt hm)]
  have he : (if (m : ℤ) = n then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0) =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) * (if m = n then 1 else 0) := by
    by_cases hmn : m = n
    · subst m; simp
    · simp [hmn, show (m : ℤ) ≠ n by exact_mod_cast hmn]
  rw [he, mul_add]
  congr 1
  calc
    _ = ∑' q : Modulus N, (Real.exp (-2 * Real.pi * m * y) : ℂ) *
        (kloostermanSum q.val m n * traceKernel 2 n m q.val) := by
      apply tsum_congr
      intro q
      have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
      have hh := integral_geometricKernel_eq_traceKernel (w := 1) (by decide) hn
        (by exact_mod_cast hm : (0 : ℤ) < m) hq hy
      simp only [Nat.reduceMul, Int.cast_natCast] at hh
      rw [hh]
      ring
    _ = _ := tsum_mul_left

end

end Erdos287.HolomorphicPoincare
