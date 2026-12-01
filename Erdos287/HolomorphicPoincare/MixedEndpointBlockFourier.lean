import Erdos287.HolomorphicPoincare.MixedGaussianParameters
import Erdos287.HolomorphicPoincare.LineFourier
import Erdos287.HolomorphicPoincare.GaussianGrouping

/-! Exact Fourier coefficients of the actual complete mixed weight-two endpoint blocks. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare Finset

set_option backward.isDefEq.respectTransparency false

theorem mixedGaussianModulusBlock_zero_eq {u v : ℕ} (hu : 0 < u) (n : ℕ) (q : MixedModulus u v)
    (z : UpperHalfPlane) :
    mixedGaussianModulusBlock hu n 0 q z = (1 / (mixedRealModulus q : ℂ) ^ 2) *
      ∑ j ∈ range (v * q.val), Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val)) *
        shiftedLineSeries n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ)) z := by
  have hc := mixedRealModulus_ne_zero hu q
  have hterm (j : ℕ) (k : ℤ) :
      gaussianLineKernel n (mixedRealModulus q) 0 z.im ((z.re + k) + (j : ℝ) / (v * q.val : ℕ)) =
        shiftedLineKernel n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ)) k z := by
    rw [shiftedLineKernel_eq]
    simp [gaussianLineKernel]
  unfold mixedGaussianModulusBlock reciprocalBlock
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun (j : ℕ) _ =>
    (shiftedLineKernel_summable n hc ((j : ℝ) / (v * q.val : ℕ)) z).mul_left
      (Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val))))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact tsum_mul_left

theorem mixedGaussianModulusBlock_zero_continuous {u v : ℕ} (hu : 0 < u) (n : ℕ) (q : MixedModulus u v) :
    Continuous (mixedGaussianModulusBlock hu n 0 q) := by
  have hc : Continuous (fun z : UpperHalfPlane => (1 / (mixedRealModulus q : ℂ) ^ 2) *
      ∑ j ∈ range (v * q.val), Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val)) *
        shiftedLineSeries n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ)) z) := by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul (shiftedLineSeries_mdifferentiable n (mixedRealModulus_ne_zero hu q) _).continuous
  convert hc using 1
  funext z
  exact mixedGaussianModulusBlock_zero_eq hu n q z

lemma sum_mixed_reciprocalPhase_phase {u v : ℕ} (n : ℕ) (q : MixedModulus u v) (m : ℤ) :
    (∑ j ∈ range (v * q.val), Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val)) *
      phase m ((j : ℝ) / (v * q.val : ℕ))) = mixedKloostermanSum q n m := by
  have hh := sum_unit_reciprocal_eq_range (v * q.val) (mixedReciprocalFrequency n q) (phase m) 0 0
  simp only [Int.cast_zero, add_zero, zero_add, reciprocalBlock] at hh
  rw [← hh]
  simp_rw [← mixedRowOfUnit_reciprocalPhase n q]
  exact sum_mixedRowOfUnit_phase u v q.val q.property.2 n m

theorem fourierCoefficient_mixedGaussianModulusBlock_zero {u v : ℕ} (hu : 0 < u) (n : ℕ)
    (q : MixedModulus u v) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (mixedGaussianModulusBlock hu n 0 q) m hy =
      mixedKloostermanSum q n m * ∫ t : ℝ,
        geometricKernel 1 n m (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) hy t := by
  have hc := mixedRealModulus_ne_zero hu q
  have hcC : (mixedRealModulus q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let W : ℕ → ℂ := fun j => Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val))
  let G : ℕ → UpperHalfPlane → ℂ := fun j => shiftedLineSeries n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ))
  have hi (j : ℕ) : IntervalIntegrable
      (fun x => W j * (G j (horocyclePoint x y hy) * phase (-m) x)) volume 0 1 :=
    (continuous_const.mul (((shiftedLineSeries_mdifferentiable n hc _).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _))).intervalIntegrable 0 1
  have he (x : ℝ) : mixedGaussianModulusBlock hu n 0 q (horocyclePoint x y hy) * phase (-m) x =
      (1 / (mixedRealModulus q : ℂ) ^ 2) * ∑ j ∈ range (v * q.val), W j * (G j (horocyclePoint x y hy) * phase (-m) x) := by
    rw [mixedGaussianModulusBlock_zero_eq]
    simp only [W, G, mul_assoc, Finset.sum_mul]
  rw [fourierCoefficient, intervalIntegral.integral_congr (fun x _ => he x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_const_mul]
  change (1 / (mixedRealModulus q : ℂ) ^ 2) * (∑ j ∈ range (v * q.val), W j * fourierCoefficient (G j) m hy) = _
  simp_rw [G, fourierCoefficient_shiftedLineSeries n hc,
    integral_shifted_holomorphicLineKernel_phase n (mixedRealModulus q) _ m hy]
  have hH : (∫ t : ℝ, holomorphicLineKernel n (mixedRealModulus q) y t * phase (-m) t) =
      (mixedRealModulus q : ℂ) ^ 2 * ∫ t : ℝ, geometricKernel 1 n m (mixedRealModulus q) hc hy t := by
    simp_rw [holomorphicLineKernel_phase_eq_geometric n hc hy]
    rw [integral_const_mul]
  rw [hH]
  simp only [← mul_assoc, ← Finset.sum_mul, W, sum_mixed_reciprocalPhase_phase]
  field_simp

end
end Erdos287.HolomorphicPoincare
