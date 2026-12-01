import Erdos287.RootDistributionReduction.TestDefinitions
import Erdos287.RootDistributionReduction.RetainedAuxiliary

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper MaynardSieve

theorem complex_sum_divisors_eq_carrier (f : ArithmeticFunction ℂ) (Q : Finset ℕ)
    (hf : ∀ d, f d ≠ 0 → d ∈ Q) {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, f d) = ∑ d ∈ Q, if d ∣ m then f d else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hm⟩
  · intro d hd hnot
    by_contra hfd
    exact hnot (Finset.mem_filter.mpr ⟨hf d hfd, Nat.dvd_of_mem_divisors hd⟩)

theorem real_moment_term_fused (P : Prop) [Decidable P] (ν upper ret g : ℝ) (C : ℂ)
    (hweight : ((ν * upper : ℝ) : ℂ) = (ret : ℂ) ^ 2 * C) :
    (((if P then ν * g else 0) * upper : ℝ) : ℂ) = C * (((if P then ret ^ 2 * g else 0) : ℝ) : ℂ) := by
  by_cases hp : P
  · simp only [hp, ite_true, Complex.ofReal_mul, Complex.ofReal_pow] at hweight ⊢
    calc
      _ = ((ν : ℂ) * upper) * g := by ring
      _ = _ := by rw [hweight]; ring
  · simp only [hp, ite_false, zero_mul, Complex.ofReal_zero, mul_zero]

theorem finite_fused_mass_exchange {ι κ : Type*} (T : Finset ι) (Q : Finset κ)
    (C : κ → ℂ) (f : ι → ℝ) (P : ι → Prop) (D : κ → ι → Prop)
    [DecidablePred P] [∀ q r, Decidable (D q r)] :
    (∑ r ∈ T, (∑ q ∈ Q, if D q r then C q else 0) * (((if P r then f r else 0) : ℝ) : ℂ)) =
      ∑ q ∈ Q, C q * ((∑ r ∈ T, if P r ∧ D q r then f r else 0 : ℝ) : ℂ) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [complex_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hp : P r <;> by_cases hd : D q r <;>
    simp only [hp, hd, and_self, false_and, and_false, ite_true, ite_false, Complex.ofReal_zero, zero_mul, mul_zero]

theorem finite_moment_fusion {ι κ : Type*} (T : Finset ι) (Q : Finset κ)
    (ν upper ret g : ι → ℝ) (C : κ → ℂ) (P : ι → Prop) (D : κ → ι → Prop)
    [DecidablePred P] [∀ q r, Decidable (D q r)]
    (hweight : ∀ r ∈ T, ((ν r * upper r : ℝ) : ℂ) =
      (ret r : ℂ) ^ 2 * ∑ q ∈ Q, if D q r then C q else 0) :
    ((∑ r ∈ T, (if P r then ν r else 0) * g r * upper r : ℝ) : ℂ) =
      ∑ q ∈ Q, C q * ((∑ r ∈ T, if P r ∧ D q r then (ret r) ^ 2 * g r else 0 : ℝ) : ℂ) := by
  classical
  rw [complex_finset_sum]
  calc
    _ = ∑ r ∈ T, (∑ q ∈ Q, if D q r then C q else 0) *
        (((if P r then (ret r) ^ 2 * g r else 0) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro r hr
      simpa only [ite_mul, zero_mul] using
        real_moment_term_fused (P r) (ν r) (upper r) (ret r) (g r) _ (hweight r hr)
    _ = _ := finite_fused_mass_exchange T Q C (fun r ↦ (ret r) ^ 2 * g r) P D

attribute [local irreducible] sieveDimension M26

def fusedSieveCarrier (N : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)⌋₊

theorem actualRhoTwoStageCoefficient_support_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualRhoTwoStageCoefficient A e N hN L R q ≠ 0) : q ∈ fusedSieveCarrier N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hq0 : q ≠ 0 := by intro hz; subst q; exact hq ArithmeticFunction.map_zero
  have hbound := convolution_support (actualTwoStageComplexCoefficient A e N hN L R) (actualRhoCoefficient A N)
    (Real.rpow_nonneg hN0.le DispersionExponents.sieveLevel)
    (fun d hd ↦ actualCoefficient_support_scale A e N hN L R
      (by rw [actualTwoStageComplexCoefficient_apply] at hd; exact Complex.ofReal_ne_zero.mp hd))
    (fun d hd ↦ (rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hd).2.1) hq
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.pos_of_ne_zero hq0, Nat.le_floor ?_⟩
  simpa only [← Real.rpow_add hN0] using hbound

theorem actualRhoTwoStageCoefficient_carrier_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : m ≠ 0) :
    (∑ q ∈ m.divisors, actualRhoTwoStageCoefficient A e N hN L R q) =
      ∑ q ∈ fusedSieveCarrier N, if q ∣ m then actualRhoTwoStageCoefficient A e N hN L R q else 0 :=
  complex_sum_divisors_eq_carrier _ _ (fun q hq ↦ actualRhoTwoStageCoefficient_support_M26 A e N hN L R hq) hm

def retainedRootTest {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R,
    if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] ∧ q ∣ A.primeForm (e (.inl 1)) r then
      (retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r) ^ 2 * g r else 0

theorem retainedRootTest_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) (q : ℕ) :
    retainedRootTest A e N hN L R g q =
      ∑ d ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        ∑ f ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) d *
            sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) f *
            pairSum A.primeSlopes (Finset.Ioc L R)
              (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] ∧ q ∣ A.primeForm (e (.inl 1)) r)
              g (extendDivisor e d) (extendDivisor e f) := by
  unfold retainedRootTest
  exact retained_square_sum_eq_full_pairs A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
    (Finset.Ioc L R)
    (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] ∧ q ∣ A.primeForm (e (.inl 1)) r) g

theorem stageTestMass_eq_retained_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) :
    (stageTestMass A e N hN L R g : ℂ) =
      ∑ q ∈ fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R q *
        (retainedRootTest A e N hN L R g q : ℂ) := by
  unfold stageTestMass baseSieveWeight retainedRootTest
  apply finite_moment_fusion (Finset.Ioc L R) (fusedSieveCarrier N)
    (fun r ↦ A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r)
    (fun r ↦ actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r))
    (fun r ↦ retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r) g
    (actualRhoTwoStageCoefficient A e N hN L R)
    (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus])
    (fun q r ↦ q ∣ A.primeForm (e (.inl 1)) r)
  intro r hr
  have hm : A.primeForm (e (.inl 1)) r ≠ 0 := ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne'
  rw [← actualRhoTwoStageCoefficient_carrier_sum A e N hN L R hm]
  exact joint_twoStage_weight_eq_retained_fused A e N hN L R r

end

end Erdos287.PairPrimeMoment
