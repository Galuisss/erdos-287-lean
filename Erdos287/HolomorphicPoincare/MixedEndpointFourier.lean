import Erdos287.HolomorphicPoincare.MixedGaussianEndpoint
import Erdos287.HolomorphicPoincare.MixedEndpointBlockFourier
import Erdos287.HolomorphicPoincare.BesselTrace

/-! The complete actual mixed weight-two Fourier and native J1 trace. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve

set_option backward.isDefEq.respectTransparency false

lemma summable_integral_norm_mixedEndpointBlock {u v n : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : MixedModulus u v => ∫ x in Ioc (0 : ℝ) 1,
      ‖mixedGaussianModulusBlock hu n 0 q (horocyclePoint x y hy) * phase (-m) x‖) := by
  have hs : Summable (fun q : MixedModulus u v =>
      gaussianLineBudget n y * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2)) := by
    simpa only [Function.comp_def, mixedArithmeticModulus] using
      (((summable_completionBudget_div_sq (N := 1) hn).comp_injective
        (mixedArithmeticModulus_injective (u := u) hv)).mul_left (gaussianLineBudget n y))
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc := (((mixedGaussianModulusBlock_zero_continuous hu n q).comp
    (horocyclePoint_continuous hy)).mul (phase_continuous (-m))).norm
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, gaussianLineBudget n y * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2) := by
      apply setIntegral_mono_on hc.integrableOn_Ioc (integrable_const _) measurableSet_Ioc
      intro x hx
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, norm_phase, mul_one]
      exact norm_mixedGaussianModulusBlock_le hu n (le_refl (0 : ℝ)) hy q _ (by simp)
    _ = _ := by simp

theorem fourierCoefficient_cuspTranslate_weightTwo_geometric {u v n : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hn : 0 < n) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn)) m hy =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m * ∫ t : ℝ,
        geometricKernel 1 n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) hy t := by
  let hu0 : 0 < u := by omega
  letI : Countable (MixedModulus u v) := by unfold MixedModulus; infer_instance
  have hi (q : MixedModulus u v) : IntegrableOn
      (fun x => mixedGaussianModulusBlock hu0 n 0 q (horocyclePoint x y hy) * phase (-m) x) (Ioc (0 : ℝ) 1) :=
    (((mixedGaussianModulusBlock_zero_continuous hu0 n q).comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  have hs := integral_tsum_of_summable_integral_norm hi (summable_integral_norm_mixedEndpointBlock hu0 hv hn m hy)
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, ∑' q : MixedModulus u v,
        mixedGaussianModulusBlock hu0 n 0 q (horocyclePoint x y hy) * phase (-m) x := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [weightTwoCuspForm_cuspTranslate_eq_mixedGrouped w hu hv hn, mixedGroupedGaussianSeries, tsum_mul_right]
    _ = ∑' q : MixedModulus u v, ∫ x in Ioc (0 : ℝ) 1,
        mixedGaussianModulusBlock hu0 n 0 q (horocyclePoint x y hy) * phase (-m) x := hs.symm
    _ = _ := by
      apply tsum_congr
      intro q
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact fourierCoefficient_mixedGaussianModulusBlock_zero hu0 n q m hy

theorem qCoefficient_weightTwo_cuspTranslate_bessel_trace {u v n m : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn)) m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m * traceKernel 2 n m (mixedRealModulus q) := by
  let E : ℂ := Real.exp (-2 * Real.pi * m)
  have hE : E ≠ 0 := by dsimp only [E]; exact_mod_cast Real.exp_ne_zero _
  have hnativ := fourierCoefficient_native (cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn)) m
    (by norm_num : (0 : ℝ) < 1)
  simp only [mul_one] at hnativ
  have hgeo := fourierCoefficient_cuspTranslate_weightTwo_geometric w hu hv hn (m : ℤ)
    (by norm_num : (0 : ℝ) < 1)
  have hkernel (q : MixedModulus u v) :
      (∫ t : ℝ, geometricKernel 1 n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q)
        (by norm_num : (0 : ℝ) < 1) t) = traceKernel 2 n m (mixedRealModulus q) * E := by
    have hq : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le (by omega : 0 < u) q)
    simpa only [Int.cast_natCast, mul_one, E] using integral_geometricKernel_eq_traceKernel
      (by decide : 1 ≤ 1) hn (by exact_mod_cast hm : (0 : ℤ) < m) hq (by norm_num : (0 : ℝ) < 1)
  apply mul_left_cancel₀ hE
  rw [← hnativ, hgeo]
  simp_rw [hkernel]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  ac_rfl

end
end Erdos287.HolomorphicPoincare
