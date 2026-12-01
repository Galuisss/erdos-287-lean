import Erdos287.HolomorphicPoincare.EndpointHolomorphic

/-! The genuine weight-two endpoint vanishes at the width-one cusp infinity. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Filter MaassPoincare UpperHalfPlane
open scoped Topology

def completionMass (N n : ℕ) : ℝ :=
  ∑' q : Modulus N, completionBudget q.val n / (q.val : ℝ) ^ 2

lemma completionMass_nonneg (N n : ℕ) : 0 ≤ completionMass N n :=
  tsum_nonneg (fun q => div_nonneg (completionBudget_nonneg q.val n) (sq_nonneg _))

theorem norm_weightTwoFunction_le {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    ‖weightTwoFunction N n z‖ ≤ ‖seed n z‖ + gaussianLineBudget n z.im * completionMass N n := by
  have hs := summable_norm_gaussianModulusBlock (N := N) hn (le_refl (0 : ℝ)) z
  have hh := hs.tsum_le_tsum
    (fun q => norm_gaussianModulusBlock_le n (le_refl (0 : ℝ)) z.im_pos q z le_rfl)
    ((summable_completionBudget_div_sq (N := N) hn).mul_left (gaussianLineBudget n z.im))
  rw [tsum_mul_left] at hh
  have ht := (norm_tsum_le_tsum_norm hs).trans hh
  change ‖groupedGaussianSeries N n 0 z‖ ≤ _
  simp only [groupedGaussianSeries, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ht)

lemma gaussianLineBudget_tendsto_atImInfty (n : ℕ) :
    Tendsto (fun z : UpperHalfPlane => gaussianLineBudget n z.im) atImInfty (𝓝 0) := by
  have hi : Tendsto (fun z : UpperHalfPlane => z.im⁻¹) atImInfty (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_comap
  have hh := (hi.const_mul Real.pi).add
    ((((hi.pow 2).const_mul (2 * Real.pi * n)).add (hi.const_mul 3)).mul
      (hi.const_mul Real.pi) |>.const_mul 2)
  convert hh using 1
  · funext z
    unfold gaussianLineBudget
    simp only [div_eq_mul_inv, inv_pow]
  · simp

theorem weightTwoFunction_isZeroAtImInfty {N n : ℕ} (hn : 0 < n) :
    IsZeroAtImInfty (weightTwoFunction N n) := by
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have hseed := (seed_isZeroAtImInfty hn).norm
  have hb := (gaussianLineBudget_tendsto_atImInfty n).mul_const (completionMass N n)
  have hh := hseed.add hb
  simp only [norm_zero, zero_mul, zero_add] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_weightTwoFunction_le hn) hh

end

end Erdos287.HolomorphicPoincare
