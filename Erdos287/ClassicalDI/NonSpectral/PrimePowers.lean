import Erdos287.ClassicalDI.NonSpectral.PrimeWindows
import Erdos287.ClassicalDI.NonSpectral.WeightBounds
import Erdos287.ClassicalDI.NonSpectral.MainBound
import Erdos287.ClassicalDI.NonSpectral.ReferenceBudget
import Erdos287.ClassicalDI.Dispersion.FusedMoment
import Erdos287.RootDistributionReduction.PrimePowers

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open Finset SinglePrimeMoment SieveModel Dispersion
open Erdos287.PairPrimeMoment (normalizedMangoldt normalizedMangoldt_sub_prime
  nonprimeNormalizedMangoldt_nonneg primePowerTerm_le affine_nonprime_mangoldt_sum_le
  finite_moment_fusion)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

private theorem primePower_scalar_budget_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {R : ℕ} (hRN : (R : ℝ) ≤ 40 * N) :
    N ^ (3 / (10 : ℝ) ^ 18) * (2 * Real.sqrt (A.primeForm i R) * Real.log (A.primeForm i R)) ≤ N ^ (9 / 10 : ℝ) := by
  let C := N ^ (1 / 1000 : ℝ)
  let X := (A.primeForm i R : ℝ)
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hC0 : 0 ≤ C := Real.rpow_nonneg hN0.le _
  have hX0 : 0 < X := by
    dsimp only [X]
    exact_mod_cast (Nat.zero_le R).trans_lt (primeForm_gt_variable A i R)
  have hlogN := Threshold.one_le_log_of_quarter_le hN
  have hlogC : Real.log N ≤ C := by
    have hp : 1 + Real.log N ≤ (1 + Real.log N) ^ (2 * (Erdos287.sieveDimension - 1)) := by
      have hh := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log N by linarith)
        (show 1 ≤ 2 * (Erdos287.sieveDimension - 1) by have := Erdos287.sieveDimension_ge_26; omega)
      simpa only [pow_one] using hh
    exact (show Real.log N ≤ 1 + Real.log N by linarith).trans (hp.trans (zeroMoment_logarithmic_loss (Threshold.legacy_quarter_le hN)))
  have hC4 : 4 ≤ C := (by norm_num : (4 : ℝ) ≤ 40000000000000).trans (constant_le_small_power A hD hN (by norm_num : (40000000000000 : ℝ) ≤ 10 ^ 100))
  have hXupper : X ≤ N ^ (101 / 100 : ℝ) :=
    (Dispersion.primeForm_endpoint_bounds A hD hN i hRN).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hsqrt : Real.sqrt X ≤ N ^ (51 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (N ^ (101 / 100 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hX0.le hXupper (by norm_num)
      _ = N ^ ((101 / 100 : ℝ) * (1 / 2)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hlogX : Real.log X ≤ 2 * C := by
    have hh := Real.log_le_log hX0 hXupper
    rw [Real.log_rpow hN0] at hh
    have hm := mul_le_mul_of_nonneg_left hlogC (by norm_num : (0 : ℝ) ≤ 101 / 100)
    nlinarith only [hh, hm, hC0]
  have hlogX0 : 0 ≤ Real.log X := Real.log_natCast_nonneg _
  have hsmall : N ^ (3 / (10 : ℝ) ^ 18) ≤ C := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  calc
    _ ≤ C * (2 * N ^ (51 / 100 : ℝ) * (2 * C)) := by gcongr
    _ = 4 * (C ^ 2 * N ^ (51 / 100 : ℝ)) := by ring
    _ ≤ C * (C ^ 2 * N ^ (51 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hC4 (by positivity)
    _ = C ^ 3 * N ^ (51 / 100 : ℝ) := by ring
    _ = N ^ ((3 / 1000 : ℝ) + 51 / 100) := by
      dsimp [C]
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

theorem weighted_normalizedMangoldt_prime_error_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (L R : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (w : ℕ → ℝ)
    (hw : ∀ r ∈ Finset.Ioc L R, 0 ≤ w r)
    (hbound : ∀ r ∈ Finset.Ioc L R, w r ≤ N ^ (3 / (10 : ℝ) ^ 18)) :
    0 ≤ (∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r)) -
        ∑ r ∈ Finset.Ioc L R, w r * A.primeIndicator i r ∧
    (∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r)) -
        (∑ r ∈ Finset.Ioc L R, w r * A.primeIndicator i r) ≤ N ^ (9 / 10 : ℝ) := by
  classical
  have heq : (∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r)) -
      (∑ r ∈ Finset.Ioc L R, w r * A.primeIndicator i r) =
      ∑ r ∈ Finset.Ioc L R, w r * (if ¬(A.primeForm i r).Prime then normalizedMangoldt (A.primeForm i r) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show w r * normalizedMangoldt (A.primeForm i r) - w r * A.primeIndicator i r =
      w r * (normalizedMangoldt (A.primeForm i r) - (if (A.primeForm i r).Prime then 1 else 0)) by
        unfold IntegerTemplate.primeIndicator; ring, normalizedMangoldt_sub_prime]
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun r hr ↦ mul_nonneg (hw r hr) (nonprimeNormalizedMangoldt_nonneg _)), ?_⟩
  have hC : 0 ≤ N ^ (3 / (10 : ℝ) ^ 18) := Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _
  calc
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) *
        ∑ r ∈ Finset.Ioc L R, if ¬(A.primeForm i r).Prime then ArithmeticFunction.vonMangoldt (A.primeForm i r) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hLr : (L : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le
      have hri : (r : ℝ) ≤ A.primeForm i r := by exact_mod_cast (primeForm_gt_variable A i r).le
      have hlog : 1 ≤ Real.log (A.primeForm i r : ℝ) := (Threshold.one_le_log_of_quarter_le hN).trans
        (Real.log_le_log (Threshold.pos_of_quarter_le hN) (hNL.trans (hLr.trans hri)))
      simpa only [ite_true] using primePowerTerm_le True (hw r hr) (hbound r hr) hlog
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) * (2 * Real.sqrt (A.primeForm i R) * Real.log (A.primeForm i R)) :=
      mul_le_mul_of_nonneg_left (affine_nonprime_mangoldt_sum_le A i L R) hC
    _ ≤ _ := primePower_scalar_budget_M0 A hD hN i hRN


def baseWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (r : ℕ) : ℝ :=
  if r ≡ 0 [MOD modulus A] then
    A.maynardWeight (SieveModel.jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r else 0

theorem baseWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (r : ℕ) : 0 ≤ baseWeight A e N hN r :=
  ite_nonneg (A.maynardWeight_nonneg _ _) le_rfl

theorem baseWeight_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : (r : ℝ) ≤ 40 * N) :
    baseWeight A e N hN r ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  unfold baseWeight
  split_ifs
  · exact (joint_maynardWeight_tiny_M0 A e hD hN hr).trans
      (Real.rpow_le_rpow_of_exponent_le
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num))
  · exact Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _

theorem stageWeight_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {r : ℕ} (hr : (r : ℝ) ≤ 40 * N) :
    baseWeight A e N hN r * actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r) ≤
      N ^ (3 / (10 : ℝ) ^ 18) := by
  unfold baseWeight
  split_ifs
  · exact rawSieveWeight_tiny_M0 A e hD hN L R hr
  · simp only [zero_mul]
    exact Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _

theorem weightedStage_eq_retained {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (g : ℕ → ℝ) :
    ((∑ r ∈ Ioc L R, (baseWeight A e N hN r *
        actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r)) * g r : ℝ) : ℂ) =
      ∑ q ∈ SieveModel.fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R q *
        (retainedRootTest A e N hN L R g q : ℂ) := by
  have he := finite_moment_fusion (Ioc L R) (SieveModel.fusedSieveCarrier N)
    (fun r => A.maynardWeight (SieveModel.jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    (fun r => actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r))
    (fun r => retainedDivisorSum A e (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    g (actualRhoTwoStageCoefficient A e N hN L R)
    (fun r => r ≡ 0 [MOD modulus A]) (fun q r => q ∣ A.primeForm (e (.inl 1)) r)
    (by
      intro r hr
      rw [← actualRhoTwoStageCoefficient_carrier_sum A e N hN L R
        ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne']
      exact SieveModel.joint_twoStage_weight_eq_retained_fused A e N hN L R r)
  simpa only [baseWeight, retainedRootTest, ite_mul, zero_mul, mul_assoc, mul_left_comm, mul_comm] using he

theorem weightedBase_eq_retained {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (g : ℕ → ℝ) :
    ((∑ r ∈ Ioc L R, baseWeight A e N hN r * g r : ℝ) : ℂ) =
      ∑ q ∈ SieveModel.rhoSieveCarrier N, actualRhoCoefficient A N q *
        (retainedRootTest A e N hN L R g q : ℂ) := by
  have he := finite_moment_fusion (Ioc L R) (SieveModel.rhoSieveCarrier N)
    (fun r => A.maynardWeight (SieveModel.jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    (fun _ => (1 : ℝ))
    (fun r => retainedDivisorSum A e (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    g (actualRhoCoefficient A N)
    (fun r => r ≡ 0 [MOD modulus A]) (fun q r => q ∣ A.primeForm (e (.inl 1)) r)
    (fun r hr => by simpa only [mul_one] using joint_weight_eq_retained_rho A e N hN r)
  simpa only [baseWeight, retainedRootTest, ite_mul, zero_mul, mul_one] using he

theorem retainedFullSignedRemainder_prime_error_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) :
    ‖retainedFullSignedRemainder A e N hN L R
        (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      retainedFullSignedRemainder A e N hN L R (A.primeIndicator (e (.inl 0)))‖ ≤
        N ^ (99 / 100 : ℝ) := by
  let f := fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)
  let p := A.primeIndicator (e (.inl 0))
  have hb := weighted_normalizedMangoldt_prime_error_M0 A hD hN (e (.inl 0)) L R hNL hRN
    (baseWeight A e N hN) (fun r _ => baseWeight_nonneg A e N hN r)
    (fun r hr => baseWeight_bound A e hD hN
      ((by exact_mod_cast (mem_Ioc.mp hr).2 : (r : ℝ) ≤ R).trans hRN))
  have hs := weighted_normalizedMangoldt_prime_error_M0 A hD hN (e (.inl 0)) L R hNL hRN
    (fun r => baseWeight A e N hN r * actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r))
    (fun r _ => mul_nonneg (baseWeight_nonneg A e N hN r) (actualUpperWeight_nonneg A e N hN L R _))
    (fun r hr => stageWeight_bound A e hD hN L R
      ((by exact_mod_cast (mem_Ioc.mp hr).2 : (r : ℝ) ≤ R).trans hRN))
  unfold retainedFullSignedRemainder
  rw [← weightedStage_eq_retained A e N hN L R f, ← weightedStage_eq_retained A e N hN L R p,
    ← weightedBase_eq_retained A e N hN L R f, ← weightedBase_eq_retained A e N hN L R p]
  have heq (a b c d t : ℂ) : (a - t * b) - (c - t * d) = (a - c) - t * (b - d) := by ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  have hsa : |(∑ r ∈ Ioc L R, baseWeight A e N hN r * actualUpperWeight A e N hN L R
      (A.primeForm (e (.inl 1)) r) * f r) -
      ∑ r ∈ Ioc L R, baseWeight A e N hN r * actualUpperWeight A e N hN L R
      (A.primeForm (e (.inl 1)) r) * p r| ≤ N ^ (9 / 10 : ℝ) := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hba : |(∑ r ∈ Ioc L R, baseWeight A e N hN r * f r) -
      ∑ r ∈ Ioc L R, baseWeight A e N hN r * p r| ≤ N ^ (9 / 10 : ℝ) := by
    rw [abs_of_nonneg hb.1]
    exact hb.2
  calc
    _ ≤ N ^ (9 / 10 : ℝ) + 4 * N ^ (9 / 10 : ℝ) :=
      add_le_add hsa (mul_le_mul (actualMain_abs_le_four A e N hN L R) hba (abs_nonneg _) (by norm_num))
    _ = 5 * N ^ (9 / 10 : ℝ) := by ring
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (9 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right (constant_le_small_power A hD hN (by norm_num : (5 : ℝ) ≤ 10 ^ 100))
        (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)
    _ = N ^ ((1 / 1000 : ℝ) + 9 / 10) := (Real.rpow_add (Threshold.pos_of_quarter_le hN) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num)

theorem retainedFullSignedRemainder_prime_error_budget {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖retainedFullSignedRemainder A e N hN L R
        (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      retainedFullSignedRemainder A e N hN L R (A.primeIndicator (e (.inl 0)))‖ ≤
        (1 / 1000000 : ℝ) * reference A N L R :=
  (retainedFullSignedRemainder_prime_error_M0 A e hD hN L R hNL hRN).trans
    (tinyPowerSaving_error_le_reference A hD hN L R hwindow (by norm_num))


end
end Erdos287.ClassicalDI.NonSpectral
