import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJointMellin

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Set Filter KernelData.Coefficients ZeroMomentMellin Erdos287.KernelIntegrals KernelData.Integrals

def augmentedWeightedKernelNorm (k : ℕ) (h δ a : ℝ) (r : ℕ) (z : (Fin k → ℝ) × ℝ) : ℝ :=
  weightedKernelNorm k h δ r z.1 * ((1 + |z.2|) ^ r * ‖KernelData.Coefficients.smallPrimeMellinDensity a z.2‖)

def augmentedWeightedPairNorm (k : ℕ) (h δ a : ℝ) (r : ℕ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : ℝ :=
  augmentedWeightedKernelNorm k h δ a r z.1 * augmentedWeightedKernelNorm k h δ a r z.2

theorem augmentedWeightedKernelNorm_nonneg (k : ℕ) (h δ a : ℝ) (r : ℕ) (z : (Fin k → ℝ) × ℝ) :
    0 ≤ augmentedWeightedKernelNorm k h δ a r z :=
  mul_nonneg (weightedKernelNorm_nonneg _ _ _ _ _) (by positivity)

theorem augmentedWeightedPairNorm_nonneg (k : ℕ) (h δ a : ℝ) (r : ℕ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : 0 ≤ augmentedWeightedPairNorm k h δ a r z :=
  mul_nonneg (augmentedWeightedKernelNorm_nonneg _ _ _ _ _ _) (augmentedWeightedKernelNorm_nonneg _ _ _ _ _ _)

theorem augmentedWeightedKernelNorm_integrable (k : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ)
    (r : ℕ) (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) : Integrable (augmentedWeightedKernelNorm k h δ a r) :=
  (weightedKernelNorm_integrable k hh δ r hr).mul_prod (KernelData.Coefficients.smallPrimeMellinDensity_weighted_integrable ha r hr)

theorem augmentedWeightedPairNorm_integrable (k : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ)
    (r : ℕ) (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) : Integrable (augmentedWeightedPairNorm k h δ a r) :=
  (augmentedWeightedKernelNorm_integrable k hh ha δ r hr).mul_prod (augmentedWeightedKernelNorm_integrable k hh ha δ r hr)

theorem augmentedWeightedPairNorm_integral (k : ℕ) (h δ a : ℝ) (r : ℕ) :
    (∫ z, augmentedWeightedPairNorm k h δ a r z) =
      (∫ z, weightedPairNorm k h δ r z) * (∫ s : ℝ, (1 + |s|) ^ r * ‖KernelData.Coefficients.smallPrimeMellinDensity a s‖) ^ 2 := by
  have hprod : (∫ z, augmentedWeightedPairNorm k h δ a r z) =
      (∫ z, augmentedWeightedKernelNorm k h δ a r z) * ∫ z, augmentedWeightedKernelNorm k h δ a r z :=
    integral_prod_mul _ _
  have hk : (∫ z, augmentedWeightedKernelNorm k h δ a r z) =
      (∫ s, weightedKernelNorm k h δ r s) * ∫ u : ℝ, (1 + |u|) ^ r * ‖KernelData.Coefficients.smallPrimeMellinDensity a u‖ :=
    by
      unfold augmentedWeightedKernelNorm
      exact integral_prod_mul (weightedKernelNorm k h δ r) (fun u : ℝ ↦ (1 + |u|) ^ r * ‖KernelData.Coefficients.smallPrimeMellinDensity a u‖)
  have hp : (∫ z, weightedPairNorm k h δ r z) =
      (∫ s, weightedKernelNorm k h δ r s) * ∫ s, weightedKernelNorm k h δ r s := integral_prod_mul _ _
  rw [hprod, hk, hp]
  ring

attribute [local irreducible] sieveDimension

theorem sieve_augmentedWeightedPairNorm_l1_bound (r : ℕ) (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) :
    (∫ z, augmentedWeightedPairNorm sieveDimension KernelData.kernelH δ (δ ^ 2) r z) ≤
      (2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3) := by
  rw [augmentedWeightedPairNorm_integral]
  have hsmall := KernelData.sieve_smallPrimeMellinDensity_weighted_l1_bound r hr
  have hs0 : 0 ≤ ∫ s : ℝ, (1 + |s|) ^ r * ‖KernelData.Coefficients.smallPrimeMellinDensity (δ ^ 2) s‖ := integral_nonneg (fun _ ↦ by positivity)
  have ht := mul_le_mul (sieve_weightedPairNorm_l1_bound r hr) (pow_le_pow_left₀ hs0 hsmall 2) (sq_nonneg _) (by positivity)
  apply ht.trans_eq
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

def augmentedFrequencyWeight (k q : ℕ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : ℝ :=
  (frequencyWeight k q z.1.1 * frequencyWeight k q z.2.1) * ((1 + |z.1.2|) ^ q * (1 + |z.2.2|) ^ q)

theorem augmentedWeightedPairNorm_add (k : ℕ) (h δ a : ℝ) (r q : ℕ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :
    augmentedWeightedPairNorm k h δ a (r + q) z =
      augmentedWeightedPairNorm k h δ a r z * augmentedFrequencyWeight k q z := by
  unfold augmentedWeightedPairNorm augmentedWeightedKernelNorm weightedKernelNorm augmentedFrequencyWeight
  rw [frequencyWeight_add, frequencyWeight_add, pow_add, pow_add]
  ring

def augmentedHighFrequencySet (k : ℕ) (H : ℝ) : Set (((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :=
  {z | (z.1.1, z.2.1) ∈ highFrequencySet k H ∨ H < |z.1.2| ∨ H < |z.2.2|}

theorem measurableSet_augmentedHighFrequencySet (k : ℕ) (H : ℝ) : MeasurableSet (augmentedHighFrequencySet k H) := by
  have ho : Measurable (fun z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) ↦ (z.1.1, z.2.1)) := by fun_prop
  have hu : Measurable (fun z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) ↦ |z.1.2|) := by fun_prop
  have hv : Measurable (fun z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) ↦ |z.2.2|) := by fun_prop
  exact ((measurableSet_highFrequencySet k H).preimage ho).union
    ((measurableSet_lt measurable_const hu).union (measurableSet_lt measurable_const hv))

theorem augmentedHighFrequency_weight_le (k q : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)} (hz : z ∈ augmentedHighFrequencySet k H) :
    (1 + H) ^ q ≤ augmentedFrequencyWeight k q z := by
  have hf1 := frequencyWeight_ge_one k q z.1.1
  have hf2 := frequencyWeight_ge_one k q z.2.1
  have hu : 1 ≤ (1 + |z.1.2|) ^ q := one_le_pow₀ (by linarith [abs_nonneg z.1.2])
  have hv : 1 ≤ (1 + |z.2.2|) ^ q := one_le_pow₀ (by linarith [abs_nonneg z.2.2])
  have hff : 1 ≤ frequencyWeight k q z.1.1 * frequencyWeight k q z.2.1 := one_le_mul_of_one_le_of_one_le hf1 hf2
  have huv : 1 ≤ (1 + |z.1.2|) ^ q * (1 + |z.2.2|) ^ q := one_le_mul_of_one_le_of_one_le hu hv
  rcases hz with ho | hs | ht
  · exact (highFrequency_weight_le k q hH ho).trans (le_mul_of_one_le_right (by linarith) huv)
  · have hp : (1 + H) ^ q ≤ (1 + |z.1.2|) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
    have hrest : 1 ≤ (frequencyWeight k q z.1.1 * frequencyWeight k q z.2.1) * (1 + |z.2.2|) ^ q :=
      one_le_mul_of_one_le_of_one_le hff hv
    exact hp.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ (1 + |z.1.2|) ^ q) hrest).trans_eq (by unfold augmentedFrequencyWeight; ring))
  · have hp : (1 + H) ^ q ≤ (1 + |z.2.2|) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
    have hrest : 1 ≤ (frequencyWeight k q z.1.1 * frequencyWeight k q z.2.1) * (1 + |z.1.2|) ^ q :=
      one_le_mul_of_one_le_of_one_le hff hu
    exact hp.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ (1 + |z.2.2|) ^ q) hrest).trans_eq (by unfold augmentedFrequencyWeight; ring))

theorem augmentedWeightedPairNorm_tail_bound (k : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ)
    (r q : ℕ) (hr : r + q + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) {H : ℝ} (hH : 0 ≤ H) :
    (∫ z in augmentedHighFrequencySet k H, augmentedWeightedPairNorm k h δ a r z) ≤
      ((1 + H) ^ q)⁻¹ * ∫ z, augmentedWeightedPairNorm k h δ a (r + q) z := by
  have hir := augmentedWeightedPairNorm_integrable k hh ha δ r (by omega)
  have hiq := augmentedWeightedPairNorm_integrable k hh ha δ (r + q) hr
  have hden : 0 < (1 + H) ^ q := pow_pos (by linarith) _
  calc
    _ ≤ ∫ z in augmentedHighFrequencySet k H, ((1 + H) ^ q)⁻¹ * augmentedWeightedPairNorm k h δ a (r + q) z := by
      apply setIntegral_mono_on hir.integrableOn (hiq.const_mul _).integrableOn (measurableSet_augmentedHighFrequencySet k H)
      intro z hz
      rw [mul_comm, ← div_eq_mul_inv]
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left (augmentedHighFrequency_weight_le k q hH hz)
        (augmentedWeightedPairNorm_nonneg _ _ _ _ _ _)).trans_eq (augmentedWeightedPairNorm_add k h δ a r q z).symm
    _ = ((1 + H) ^ q)⁻¹ * ∫ z in augmentedHighFrequencySet k H, augmentedWeightedPairNorm k h δ a (r + q) z := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hiq
      (Filter.Eventually.of_forall (augmentedWeightedPairNorm_nonneg _ _ _ _ _))) (inv_nonneg.mpr hden.le)

theorem sieve_augmentedWeightedPairNorm_tail_bound (r q : ℕ)
    (hr : r + q + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) {H : ℝ} (hH : 0 ≤ H) :
    (∫ z in augmentedHighFrequencySet sieveDimension H,
      augmentedWeightedPairNorm sieveDimension KernelData.kernelH δ (δ ^ 2) r z) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3) / (1 + H) ^ q := by
  exact (augmentedWeightedPairNorm_tail_bound sieveDimension KernelData.kernelH_pos (by norm_num [δ]) δ r q hr hH).trans
    ((mul_le_mul_of_nonneg_left (sieve_augmentedWeightedPairNorm_l1_bound (r + q) hr) (by positivity)).trans_eq (by ring))

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
