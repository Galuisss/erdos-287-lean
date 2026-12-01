import Erdos287.ClassicalDI.NonSpectral.DivisorBounds
import Erdos287.ClassicalDI.Dispersion.RootWeights
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.ClassicalDI.SieveModel.MainTerm
import Erdos287.ClassicalDI.SieveModel.CoefficientBounds
import Erdos287.RootDistributionReduction.WeightBounds

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open SinglePrimeMoment SieveModel LinearSieve
open Erdos287.PairPrimeMoment (maynardWeight_le_divisorProduct_sq)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem primeForm_cube_bound (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {r : ℕ}
    (hr : (r : ℝ) ≤ 40 * N) : (A.primeForm i r : ℝ) ≤ N ^ (3 : ℕ) := by
  exact (Dispersion.primeForm_endpoint_bounds A hD hN i hr).trans
    ((Real.rpow_le_rpow_of_exponent_le
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
      (by norm_num : (1 + 1 / (10 : ℝ) ^ 18) ≤ 3)).trans_eq (Real.rpow_natCast N 3))

theorem actualUpperWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R m : ℕ) :
    0 ≤ actualUpperWeight A e N hN L R m := twoStageWeight_nonneg _ _ _ _ _ _

theorem affine_divisorProduct_tiny_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : (r : ℝ) ≤ 40 * N) :
    (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hform (i : Fin sieveDimension) : (A.primeForm i r : ℝ) ≤ N ^ 3 := primeForm_cube_bound A hD hN i hr
  have hi (i : Fin sieveDimension) : ((A.primeForm i r).divisors.card : ℝ) ^ sieveDimension ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    divisor_pow_le_tiny_rpow_M0 hN ((Nat.zero_le r).trans_lt (primeForm_gt_variable A i r)) (hform i) le_rfl
  have hp : (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ^ sieveDimension ≤
      (N ^ (1 / (10 : ℝ) ^ 18)) ^ sieveDimension := by
    rw [← Finset.prod_pow]
    have ht := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (i : Fin sieveDimension) _ ↦ pow_nonneg (by positivity) sieveDimension) (fun i _ ↦ hi i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using ht
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _) sieveDimension_pos.ne').mp hp

theorem joint_maynardWeight_tiny_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : (r : ℝ) ≤ 40 * N) :
    A.maynardWeight (SieveModel.jointSmallCoefficients A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hc : ∀ d, |SieveModel.jointSmallCoefficients A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) d| ≤ 1 := by
    intro d
    unfold SieveModel.jointSmallCoefficients
    apply abs_jointProductCoefficients_le_one
    · exact Dispersion.abs_markedCoefficients_le_one e N _
    · intro a
      simp only [KernelData.Coefficients.smallPrimeCoefficients_apply]
      exact KernelData.Coefficients.abs_smallPrimeCoefficient_le_one _ _ _ _ _

  calc
    _ ≤ (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ^ 2 := maynardWeight_le_divisorProduct_sq A _ hc r
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (affine_divisorProduct_tiny_M0 A hD hN hr) 2
    _ = _ := by rw [← Real.rpow_mul_natCast (Threshold.pos_of_quarter_le hN).le]; congr 1; ring

theorem actualUpperWeight_le_divisor_fourth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : 0 < m) : actualUpperWeight A e N hN L R m ≤ (m.divisors.card : ℝ) ^ 4 := by
  have heq := LinearSieve.sum_divisors_twoStageCoefficient (smallStageSieve A e N hN L R) (Erdos287.PairPrimeMoment.largeStagePrimes N)
    (fun _ hp ↦ Erdos287.PairPrimeMoment.largeStagePrimes_prime hp) N (Erdos287.PairPrimeMoment.primeCutoff N) (largeSieveLevel N)
    (stage_products_coprime A e N hN L R) m hm
  change (∑ q ∈ m.divisors, actualCoefficient A e N hN L R q) = actualUpperWeight A e N hN L R m at heq
  rw [← heq]
  calc
    _ ≤ ∑ q ∈ m.divisors, |actualCoefficient A e N hN L R q| := Finset.sum_le_sum fun q _ ↦ le_abs_self _
    _ ≤ ∑ q ∈ m.divisors, (m.divisors.card : ℝ) ^ 3 := by
      apply Finset.sum_le_sum
      intro q hq
      apply (actualCoefficient_divisor_bound A e N hN L R q).trans
      apply pow_le_pow_left₀ (by positivity) _ 3
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' (Nat.dvd_of_mem_divisors hq))
    _ = _ := by simp; ring

def rawSieveWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ) : ℝ :=
  A.maynardWeight (SieveModel.jointSmallCoefficients A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r *
    actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r)

theorem rawSieveWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ) :
    0 ≤ rawSieveWeight A e N hN L R r :=
  mul_nonneg (A.maynardWeight_nonneg _ _) (actualUpperWeight_nonneg A e N hN L R _)

theorem rawSieveWeight_tiny_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {r : ℕ} (hr : (r : ℝ) ≤ 40 * N) :
    rawSieveWeight A e N hN L R r ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hp : 0 < A.primeForm (e (.inl 1)) r := (Nat.zero_le r).trans_lt (primeForm_gt_variable A _ r)
  have hform : (A.primeForm (e (.inl 1)) r : ℝ) ≤ N ^ 3 := primeForm_cube_bound A hD hN _ hr
  have hupper := (actualUpperWeight_le_divisor_fourth A e N hN L R hp).trans
    (divisor_pow_le_tiny_rpow_M0 hN hp hform (by have := Threshold.dimension_ge_26; omega : 4 ≤ sieveDimension))
  have hw := joint_maynardWeight_tiny_M0 A e hD hN hr
  unfold rawSieveWeight
  apply (mul_le_mul hw hupper (actualUpperWeight_nonneg A e N hN L R _) (by positivity)).trans_eq
  rw [← Real.rpow_add (Threshold.pos_of_quarter_le hN)]
  congr 1
  ring


end
end Erdos287.ClassicalDI.NonSpectral
