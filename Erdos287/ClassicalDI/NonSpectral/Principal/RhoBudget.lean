import Erdos287.ClassicalDI.NonSpectral.Principal.RootBounds
import Erdos287.ClassicalDI.NonSpectral.MainBound
import Erdos287.RootDistributionReduction.FiniteAbelNorm
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.ClassicalDI.NonSpectral.Principal

noncomputable section

open Finset SinglePrimeMoment
open Erdos287.PairPrimeMoment (finiteAbelTransform finiteAbelTransform_norm_le)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem canonicalRhoUnitPrefixError_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N)
    (ht : t ∈ Icc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)) :
    ‖canonicalWeightedUnitPrefix A e N hN L (SieveModel.rhoSieveCarrier N) (SieveModel.actualRhoCoefficient A N) t‖ ≤ N ^ (49 / 50 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have htt := mem_Icc.mp ht
  have hNX : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt.2).trans (Dispersion.primeForm_endpoint_bounds A hD hN _ hRN)
  unfold canonicalWeightedUnitPrefix
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ SieveModel.rhoSieveCarrier N, ‖SieveModel.actualRhoCoefficient A N q‖ * N ^ (974 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul]
      have hh := rhoSieveCarrier_bounds hN1 hq
      exact mul_le_mul_of_nonneg_left (canonicalRetainedUnitPrefixError_bound_M0 A e hD hN q _ t
        hh.1 hh.2 hNX htt.1 htN) (norm_nonneg _)
    _ = (∑ q ∈ SieveModel.rhoSieveCarrier N, ‖SieveModel.actualRhoCoefficient A N q‖) * N ^ (974 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) := by rw [sum_mul]
    _ ≤ N ^ (4 * δ ^ 2 + 1 / (10 : ℝ) ^ 18) * N ^ (974 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right (actualRhoCoefficient_l1_M0 A hN) (by positivity)
    _ = N ^ (974 / 1000 + 2 * δ + 4 * δ ^ 2 + 2 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])


theorem canonicalRhoUnitPrimeError_Abel_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalRhoUnitPrimeError A e N hN L R)‖ ≤ N ^ (99 / 100 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have hΘ : ‖(SieveModel.actualMain A e N hN L R : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact actualMain_abs_le_four A e N hN L R
  have hc : (4 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    constant_le_small_power A hD hN (by norm_num)
  apply finiteAbelTransform_norm_le _ _ hform
    ((Threshold.one_le_log_of_quarter_le hN).trans (Real.log_le_log hN0 hstart)) _ _
  intro t ht
  unfold canonicalRhoUnitPrimeError
  rw [norm_mul]
  calc
    _ ≤ 4 * N ^ (49 / 50 : ℝ) := mul_le_mul hΘ (canonicalRhoUnitPrefixError_M0 A e hD hN L R t hNL hRN ht)
      (norm_nonneg _) (by norm_num)
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (49 / 50 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = N ^ (981 / 1000 : ℝ) := by rw [← Real.rpow_add hN0]; congr 1; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)



end
end Erdos287.ClassicalDI.NonSpectral.Principal
