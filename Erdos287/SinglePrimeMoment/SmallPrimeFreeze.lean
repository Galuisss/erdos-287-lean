import Erdos287.SinglePrimeMoment.SmallPrimeProduct
import Erdos287.ZeroMomentMellin.FrozenPrimes

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin EulerFactors

def finiteCoordinateModel (P : Finset ℕ) (z w : ℂ) : ℂ :=
  ∏ p ∈ P, coordinateModel (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w))

def finiteFrozenProduct (P : Finset ℕ) : ℂ := ∏ p ∈ P, (1 - 1 / (p : ℂ))

def finiteCoordinateLogError (P : Finset ℕ) (z w : ℂ) : ℂ :=
  ∑ p ∈ P, (coordinateLog (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w)) -
    Complex.log (1 - 1 / (p : ℂ)))

theorem finiteFrozenProduct_ne_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    finiteFrozenProduct P ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  apply one_sub_ne_zero
  rw [norm_div, norm_one, Complex.norm_natCast]
  exact (div_le_iff₀ (by positivity : 0 < (p : ℝ))).mpr (by linarith)

theorem exp_finiteCoordinateLogError {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    Complex.exp (finiteCoordinateLogError P z w) = finiteCoordinateModel P z w / finiteFrozenProduct P := by
  unfold finiteCoordinateLogError finiteCoordinateModel finiteFrozenProduct
  rw [Complex.exp_sum, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Complex.exp_sub, exp_coordinateLog (by positivity)
    ((div_le_iff₀ hp0).mpr (by linarith))
    (norm_primePower_le (by linarith) hz) (norm_primePower_le (by linarith) hw)
    (norm_primePower_le (by linarith) (by simpa only [Complex.add_re] using add_nonneg hz hw)),
    Complex.exp_log]
  apply one_sub_ne_zero
  rw [norm_div, norm_one, Complex.norm_natCast]
  exact (div_le_iff₀ hp0).mpr (by linarith)

theorem finiteCoordinateLogError_norm_le {P : Finset ℕ} {y : ℕ}
    (hP : P ⊆ Nat.primesLE y) (hy : 6 ≤ Real.log y)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖finiteCoordinateLogError P z w‖ ≤ 8 * (‖z‖ + ‖w‖) * Real.log y := by
  calc
    _ ≤ ∑ p ∈ P, ‖coordinateLog (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w)) -
        Complex.log (1 - 1 / (p : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P, 4 * (‖z‖ + ‖w‖) * Real.log p / p := by
      apply Finset.sum_le_sum
      intro p hp
      exact coordinate_log_freeze (by exact_mod_cast (Nat.prime_of_mem_primesLE (hP hp)).two_le) hz hw
    _ ≤ ∑ p ∈ Nat.primesLE y, 4 * (‖z‖ + ‖w‖) * Real.log p / p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hP
      intro p hp _
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg p)) (by positivity)
    _ = 4 * (‖z‖ + ‖w‖) * (∑ p ∈ Nat.primesLE y, Real.log p / p) := by
      simp only [Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left (WeightedPrimes.sum_log_div_prime_le_two_log y hy)
        (show 0 ≤ 4 * (‖z‖ + ‖w‖) by positivity)
      nlinarith

theorem finiteCoordinateModel_freeze {P : Finset ℕ} {y : ℕ}
    (hP : P ⊆ Nat.primesLE y) (hy : 6 ≤ Real.log y)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    (hsmall : 8 * (‖z‖ + ‖w‖) * Real.log y ≤ 1) :
    ‖finiteCoordinateModel P z w / finiteFrozenProduct P - 1‖ ≤ 16 * (‖z‖ + ‖w‖) * Real.log y := by
  rw [← exp_finiteCoordinateLogError (fun p hp ↦ Nat.prime_of_mem_primesLE (hP hp)) hz hw]
  have hb := finiteCoordinateLogError_norm_le hP hy hz hw
  apply (Complex.norm_exp_sub_one_le (hb.trans hsmall)).trans
  nlinarith

end

end Erdos287.SinglePrimeMoment
