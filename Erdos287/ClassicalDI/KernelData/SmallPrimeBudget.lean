import Erdos287.ClassicalDI.KernelData.DerivativeBudget
import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrimeBudget

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

open MeasureTheory

attribute [local irreducible] sieveDimension M0

theorem sieve_smallFourierDecayBudget_le_power {r : ℕ} (_hr : r ≤ Integrals.kernelDerivativeOrder + 1) :
    Coefficients.smallFourierDecayBudget (δ ^ 2) r ≤ (sieveDimension : ℝ) ^ (8 * r + 2) := by
  have hk : (400000001 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_ge_kernel_bound
  have hh : 0 < δ ^ 2 := by norm_num [δ]
  have hH : |(δ ^ 2)⁻¹| ≤ (sieveDimension : ℝ) ^ 3 := by
    norm_num [δ]
    have hp : (1000000 : ℝ) ^ 3 ≤ (sieveDimension : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith : (1000000 : ℝ) ≤ sieveDimension) 3
    norm_num at hp
    linarith
  have hB : Coefficients.cutoffDerivativeBase ≤ (sieveDimension : ℝ) ^ 2 := by
    have hm : Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta Integrals.kernelDerivativeOrder; rfl
    unfold Coefficients.cutoffDerivativeBase
    rw [hm]
    push_cast
    nlinarith
  exact Coefficients.smallFourierDecayBudget_le_power hh (by linarith) (by norm_num [δ]) (by norm_num [δ]) hH hB r

private theorem dimension_power_le_budget (k a : ℕ) (ha : a ≤ k ^ 2) :
    (k : ℝ) ^ a ≤ (2 : ℝ) ^ (k ^ 3) := by
  have htwo : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
  calc
    _ ≤ ((2 : ℝ) ^ k) ^ a := pow_le_pow_left₀ (Nat.cast_nonneg _) htwo a
    _ = (2 : ℝ) ^ (k * a) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left k ha).trans_eq (by ring))

theorem sieve_smallFourierDecayBudget_le {r : ℕ} (hr : r ≤ Integrals.kernelDerivativeOrder + 1) :
    Coefficients.smallFourierDecayBudget (δ ^ 2) r ≤ (2 : ℝ) ^ (sieveDimension ^ 3) := by
  apply (sieve_smallFourierDecayBudget_le_power hr).trans
  apply dimension_power_le_budget
  have hk : 400000001 ≤ sieveDimension := sieveDimension_ge_kernel_bound
  have hm : Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta Integrals.kernelDerivativeOrder; rfl
  rw [hm] at hr
  nlinarith

theorem sieve_smallPrimeMellinDensity_decay (s : ℝ) :
    ‖Coefficients.smallPrimeMellinDensity (δ ^ 2) s‖ ≤
      (2 : ℝ) ^ (sieveDimension ^ 3) / (1 + |s|) ^ Integrals.kernelDerivativeOrder := by
  have hh : 0 < δ ^ 2 := by norm_num [δ]
  exact (Coefficients.smallPrimeMellinCoefficient_decay hh Integrals.kernelDerivativeOrder (by omega) (-s)).trans
    (by rw [abs_neg]; exact div_le_div_of_nonneg_right (sieve_smallFourierDecayBudget_le (by omega)) (by positivity))

theorem sieve_smallPrimeMellinDensity_weighted_l1_bound (r : ℕ)
    (hr : r + 2 ≤ Integrals.kernelDerivativeOrder + 1) :
    (∫ s : ℝ, (1 + |s|) ^ r * ‖Coefficients.smallPrimeMellinDensity (δ ^ 2) s‖) ≤ (2 : ℝ) ^ (sieveDimension ^ 3) := by
  have hk : (400000001 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_ge_kernel_bound
  have hh : 0 < δ ^ 2 := by norm_num [δ]
  apply (Coefficients.smallPrimeMellinDensity_weighted_l1_bound hh r hr).trans
  calc
    _ ≤ (sieveDimension : ℝ) * (sieveDimension : ℝ) ^ (8 * (r + 2) + 2) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) (sieve_smallFourierDecayBudget_le_power hr)
        (Coefficients.smallFourierDecayBudget_nonneg hh _) (by linarith)
    _ = (sieveDimension : ℝ) ^ (8 * (r + 2) + 3) := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using (pow_succ' (sieveDimension : ℝ) (8 * (r + 2) + 2)).symm
    _ ≤ _ := by
      apply dimension_power_le_budget
      have hm : Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta Integrals.kernelDerivativeOrder; rfl
      rw [hm] at hr
      have hkN : 400000001 ≤ sieveDimension := sieveDimension_ge_kernel_bound
      nlinarith


end

end Erdos287.ClassicalDI.KernelData
