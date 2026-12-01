import Erdos287.HolomorphicPoincare.LineFourier

/-! Actual Fourier coefficients of each complete weight-two arithmetic modulus block. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare Finset

lemma sum_reciprocalPhase_phase (q : ℕ) [NeZero q] (n : ℕ) (m : ℤ) :
    (∑ j ∈ range q, Kloosterman.reciprocalPhase q n (j : ZMod q) *
      phase m ((j : ℝ) / q)) = kloostermanSum q m n := by
  have hh := sum_unit_reciprocal_eq_range q (n : ℤ) (phase m) 0 0
  simp only [Int.cast_zero, add_zero, zero_add, reciprocalBlock] at hh
  rw [← hh]
  simp_rw [← rowOfUnit_reciprocalPhase q (one_dvd q)]
  exact sum_rowOfUnit_phase q (one_dvd q) n m

theorem fourierCoefficient_gaussianModulusBlock_zero {N : ℕ} (n : ℕ)
    (q : Modulus N) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (gaussianModulusBlock n 0 q) m hy =
      kloostermanSum q.val m n * ∫ t : ℝ,
        geometricKernel 1 n m (q.val : ℝ) (by exact_mod_cast NeZero.ne q.val) hy t := by
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hcC : (q.val : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  let W : ℕ → ℂ := fun j => Kloosterman.reciprocalPhase q.val n (j : ZMod q.val)
  let G : ℕ → UpperHalfPlane → ℂ := fun j => shiftedLineSeries n q.val ((j : ℝ) / q.val)
  have hi (j : ℕ) : IntervalIntegrable
      (fun x => W j * (G j (horocyclePoint x y hy) * phase (-m) x)) volume 0 1 :=
    (continuous_const.mul (((shiftedLineSeries_mdifferentiable n hc _).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _))).intervalIntegrable 0 1
  have he (x : ℝ) : gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x =
      (1 / (q.val : ℂ) ^ 2) * ∑ j ∈ range q.val,
        W j * (G j (horocyclePoint x y hy) * phase (-m) x) := by
    rw [gaussianModulusBlock_zero_eq]
    simp only [W, G, mul_assoc, Finset.sum_mul]
  rw [fourierCoefficient, intervalIntegral.integral_congr (fun x _ => he x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_const_mul]
  change (1 / (q.val : ℂ) ^ 2) *
    (∑ j ∈ range q.val, W j * fourierCoefficient (G j) m hy) = _
  simp_rw [G, fourierCoefficient_shiftedLineSeries n hc,
    integral_shifted_holomorphicLineKernel_phase n q.val _ m hy]
  have hH : (∫ t : ℝ, holomorphicLineKernel n q.val y t * phase (-m) t) =
      (q.val : ℂ) ^ 2 * ∫ t : ℝ, geometricKernel 1 n m q.val hc hy t := by
    simp_rw [holomorphicLineKernel_phase_eq_geometric n hc hy]
    rw [integral_const_mul]
    simp only [Complex.ofReal_natCast]
  rw [hH]
  simp only [← mul_assoc, ← Finset.sum_mul, W, sum_reciprocalPhase_phase]
  field_simp

end

end Erdos287.HolomorphicPoincare
