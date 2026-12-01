import Erdos287.ClassicalDI.SieveModel.FusedSupport
import Erdos287.RootDistributionReduction.RetainedAuxiliary

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def retainedRootTest {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (g : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ r ∈ Ioc L R, if r ≡ 0 [MOD modulus A] ∧ q ∣ A.primeForm (e (.inl 1)) r then
    (retainedDivisorSum A e (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r) ^ 2 * g r else 0

theorem retainedRootTest_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (g : ℕ → ℝ) (q : ℕ) :
    retainedRootTest A e N hN L R g q =
      ∑ d ∈ (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
      ∑ f ∈ (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
        SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) d *
        SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f *
        MaynardSieve.pairSum A.primeSlopes (Ioc L R)
          (fun r => r ≡ 0 [MOD modulus A] ∧ q ∣ A.primeForm (e (.inl 1)) r)
          g (extendDivisor e d) (extendDivisor e f) := by
  exact retained_square_sum_eq_full_pairs A e _ _ _ _

theorem twoStageMoment_eq_retained_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (twoStageMoment A e N hN L R : ℂ) =
      ∑ q ∈ SieveModel.fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R q *
        (retainedRootTest A e N hN L R (A.primeIndicator (e (.inl 0))) q : ℂ) := by
  have he := finite_moment_fusion (Ioc L R) (SieveModel.fusedSieveCarrier N)
    (fun r => A.maynardWeight (jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    (fun r => actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r))
    (fun r => retainedDivisorSum A e (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    (A.primeIndicator (e (.inl 0))) (actualRhoTwoStageCoefficient A e N hN L R)
    (fun r => r ≡ 0 [MOD modulus A]) (fun q r => q ∣ A.primeForm (e (.inl 1)) r)
    (by
      intro r hr
      rw [← actualRhoTwoStageCoefficient_carrier_sum A e N hN L R
        ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne']
      exact joint_twoStage_weight_eq_retained_fused A e N hN L R r)
  simpa only [SieveModel.twoStageMoment, SieveModel.sourceWeight, retainedRootTest, ite_mul, zero_mul] using he

theorem joint_weight_eq_retained_rho {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (r : ℕ) :
    (A.maynardWeight (jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r : ℂ) =
      (retainedDivisorSum A e (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r : ℂ) ^ 2 *
        ∑ q ∈ SieveModel.rhoSieveCarrier N, if q ∣ A.primeForm (e (.inl 1)) r then actualRhoCoefficient A N q else 0 := by
  have hm := ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne'
  rw [← complex_sum_divisors_eq_carrier _ (SieveModel.rhoSieveCarrier N)
    (fun d hd => SieveModel.actualRhoCoefficient_mem_carrier A hN hd) hm,
    SieveModel.actualRhoCoefficient, ClassicalDI.FactorableUpper.rhoExpandedCoefficient_divisor_sum,
    SieveModel.jointSmallCoefficients, jointProduct_maynardWeight, divisorPolynomial_eq_divisor_sum _ hm]
  simp only [KernelData.Coefficients.smallPrimeCoefficients_apply,
    KernelData.Coefficients.smallPrimeSquareWeight, Complex.ofReal_mul, Complex.ofReal_pow]

theorem sourceMass_eq_retained_rho {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (sourceMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R : ℂ) =
      ∑ q ∈ SieveModel.rhoSieveCarrier N, actualRhoCoefficient A N q *
        (retainedRootTest A e N hN L R (A.primeIndicator (e (.inl 0))) q : ℂ) := by
  have he := finite_moment_fusion (Ioc L R) (SieveModel.rhoSieveCarrier N)
    (fun r => A.maynardWeight (jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    (fun _ => (1 : ℝ))
    (fun r => retainedDivisorSum A e (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r)
    (A.primeIndicator (e (.inl 0))) (actualRhoCoefficient A N)
    (fun r => r ≡ 0 [MOD modulus A]) (fun q r => q ∣ A.primeForm (e (.inl 1)) r)
    (fun r hr => by simpa only [mul_one] using joint_weight_eq_retained_rho A e N hN r)
  simpa only [SieveModel.sourceMass, SieveModel.sourceWeight, retainedRootTest, ite_mul, zero_mul, mul_one] using he

def retainedFullSignedRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (g : ℕ → ℝ) : ℂ :=
  (∑ q ∈ SieveModel.fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R q *
    (retainedRootTest A e N hN L R g q : ℂ)) - (actualMain A e N hN L R : ℂ) *
    ∑ q ∈ SieveModel.rhoSieveCarrier N, actualRhoCoefficient A N q * (retainedRootTest A e N hN L R g q : ℂ)

theorem D1_eq_retainedFull {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (D1 A e N hN L R : ℂ) =
      retainedFullSignedRemainder A e N hN L R (A.primeIndicator (e (.inl 0))) := by
  calc
    _ = (twoStageMoment A e N hN L R : ℂ) -
        (sourceMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R : ℂ) *
          (actualMain A e N hN L R : ℂ) := by
      rw [twoStageMoment_eq_main_add_D1, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [twoStageMoment_eq_retained_fused A e N hN L R, sourceMass_eq_retained_rho A e N hN L R]
      unfold retainedFullSignedRemainder
      ring

end
end Erdos287.ClassicalDI.Dispersion
