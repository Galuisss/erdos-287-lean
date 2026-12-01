import Erdos287.RootDistributionReduction.FusedStage

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper

def restrictArithmeticFunction (Q : Finset ℕ) (w : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun q ↦ if q ∈ Q then w q else 0, by split_ifs <;> simp only [ArithmeticFunction.map_zero]⟩

theorem restrictArithmeticFunction_apply (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (q : ℕ) :
    restrictArithmeticFunction Q w q = if q ∈ Q then w q else 0 := rfl

theorem restrictArithmeticFunction_ne_zero (Q : Finset ℕ) (w : ArithmeticFunction ℂ) (q : ℕ) :
    restrictArithmeticFunction Q w q ≠ 0 ↔ q ∈ Q ∧ w q ≠ 0 := by
  classical
  change (if q ∈ Q then w q else 0) ≠ 0 ↔ _
  by_cases hq : q ∈ Q <;> simp only [hq, ite_true, ite_false, true_and, false_and, ne_eq, not_true_eq_false]

theorem rho_moment_fusion (ν ret rho upper : ℝ) (C : ℂ)
    (hν : ν = ret ^ 2 * rho) (hC : C = (upper : ℂ) * rho) :
    ((ν * upper : ℝ) : ℂ) = (ret : ℂ) ^ 2 * C := by
  rw [hν, hC]
  push_cast
  ring

theorem scalar_ite_swap (P : Prop) [Decidable P] (a b : ℝ) :
    a * (if P then b else 0) = b * (if P then a else 0) := by
  by_cases hp : P <;> simp only [hp, ite_true, ite_false, mul_zero, mul_comm]

attribute [local irreducible] sieveDimension M26

def rangeUpperWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ q ∈ Q, if q ∣ m then actualCoefficient A e N hN L R q else 0

def rangeRhoTwoStageCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) : ArithmeticFunction ℂ :=
  restrictArithmeticFunction Q (actualTwoStageComplexCoefficient A e N hN L R) * actualRhoCoefficient A N

theorem rangeRhoTwoStageCoefficient_divisor_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, rangeRhoTwoStageCoefficient A e N hN L R Q d) =
      (rangeUpperWeight A e N hN L R Q m : ℂ) *
        (smallPrimeSquareWeight (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)
          (rhoPrimeCutoff N) (sieveDelta ^ 2) N m : ℂ) := by
  classical
  rw [rangeRhoTwoStageCoefficient, sum_divisors_convolution_of_coprime_support _ _
    (fun q hq r hr ↦ (rho_coprime_actual_twoStage_support A e N hN L R hr
      ((restrictArithmeticFunction_ne_zero Q _ q).mp hq).2).symm)]
  rw [actualRhoCoefficient, rhoExpandedCoefficient_divisor_sum]
  congr 1
  rw [complex_sum_divisors_eq_carrier _ Q (fun d hd ↦ ((restrictArithmeticFunction_ne_zero Q _ d).mp hd).1) hm]
  rw [rangeUpperWeight, complex_finset_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hc : restrictArithmeticFunction Q (actualTwoStageComplexCoefficient A e N hN L R) q =
      (actualCoefficient A e N hN L R q : ℂ) := by
    rw [restrictArithmeticFunction_apply, ite_eq_left hq, actualTwoStageComplexCoefficient_apply]
  by_cases hd : q ∣ m <;> simp only [hd, ite_true, ite_false, Complex.ofReal_zero, hc]

theorem rangeRhoTwoStageCoefficient_support_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) {d : ℕ} (hd : rangeRhoTwoStageCoefficient A e N hN L R Q d ≠ 0) :
    d ∈ fusedSieveCarrier N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hd0 : d ≠ 0 := by intro hz; subst d; exact hd ArithmeticFunction.map_zero
  have hbound := convolution_support (restrictArithmeticFunction Q (actualTwoStageComplexCoefficient A e N hN L R))
    (actualRhoCoefficient A N) (Real.rpow_nonneg hN0.le DispersionExponents.sieveLevel)
    (fun q hq ↦ actualCoefficient_support_scale A e N hN L R
      (by have hh := ((restrictArithmeticFunction_ne_zero Q _ q).mp hq).2
          rw [actualTwoStageComplexCoefficient_apply] at hh
          exact Complex.ofReal_ne_zero.mp hh))
    (fun q hq ↦ (rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hq).2.1) hd
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, Nat.le_floor ?_⟩
  simpa only [← Real.rpow_add hN0] using hbound

theorem joint_range_weight_fusion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (r : ℕ) :
    ((A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r *
      rangeUpperWeight A e N hN L R Q (A.primeForm (e (.inl 1)) r) : ℝ) : ℂ) =
      ((retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r : ℝ) : ℂ) ^ 2 *
        ∑ d ∈ (A.primeForm (e (.inl 1)) r).divisors, rangeRhoTwoStageCoefficient A e N hN L R Q d := by
  apply rho_moment_fusion
  · simpa only [sieveJointSmallCoefficients, sieveMarkedCoefficients, sieveCoefficients] using
      jointSmall_maynardWeight_factorization A e _ _ sieveKernelH sieveDelta (sieveDelta ^ 2) N sieveKernelH_pos
        (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) r
  · exact rangeRhoTwoStageCoefficient_divisor_sum A e N hN L R Q
      ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne'

def rangeStageTestMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R, baseSieveWeight A e N hN r * g r *
    rangeUpperWeight A e N hN L R Q (A.primeForm (e (.inl 1)) r)

theorem rangeStageTestMass_eq_retained_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) :
    (rangeStageTestMass A e N hN L R Q g : ℂ) =
      ∑ d ∈ fusedSieveCarrier N, rangeRhoTwoStageCoefficient A e N hN L R Q d *
        (retainedRootTest A e N hN L R g d : ℂ) := by
  unfold rangeStageTestMass baseSieveWeight retainedRootTest
  apply finite_moment_fusion (Finset.Ioc L R) (fusedSieveCarrier N)
    (fun r ↦ A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r)
    (fun r ↦ rangeUpperWeight A e N hN L R Q (A.primeForm (e (.inl 1)) r))
    (fun r ↦ retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r) g
    (rangeRhoTwoStageCoefficient A e N hN L R Q)
    (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus])
    (fun q r ↦ q ∣ A.primeForm (e (.inl 1)) r)
  intro r hr
  rw [← complex_sum_divisors_eq_carrier _ (fusedSieveCarrier N)
    (fun d hd ↦ rangeRhoTwoStageCoefficient_support_M26 A e N hN L R Q hd)
    ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne']
  exact joint_range_weight_fusion A e N hN L R Q r

theorem rangeStageTestMass_eq_root_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (g : ℕ → ℝ) :
    rangeStageTestMass A e N hN L R Q g =
      ∑ q ∈ Q, actualCoefficient A e N hN L R q * rootTestMass A e N hN L R g q := by
  unfold rangeStageTestMass rangeUpperWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [rootTestMass, finiteRootMass_eq_divisibility _ _ _ _ (hQ q hq), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  exact scalar_ite_swap (q ∣ A.primeForm (e (.inl 1)) r) _ _

/-- Each original q range keeps its exact signed density comparison while the
ρ coordinate is removed from the auxiliary tuples and fused into the true weight. -/
theorem signed_range_eq_retained_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (g : ℕ → ℝ) :
    ((∑ q ∈ Q, actualCoefficient A e N hN L R q *
      (rootTestMass A e N hN L R g q - LinearSieve.primeDensity q * singleTestMass A e N hN L R g) : ℝ) : ℂ) =
      (∑ d ∈ fusedSieveCarrier N, rangeRhoTwoStageCoefficient A e N hN L R Q d *
        (retainedRootTest A e N hN L R g d : ℂ)) -
      ((∑ q ∈ Q, actualCoefficient A e N hN L R q * LinearSieve.primeDensity q : ℝ) : ℂ) *
        (singleTestMass A e N hN L R g : ℂ) := by
  have heq : (∑ q ∈ Q, actualCoefficient A e N hN L R q *
      (rootTestMass A e N hN L R g q - LinearSieve.primeDensity q * singleTestMass A e N hN L R g)) =
      rangeStageTestMass A e N hN L R Q g -
        (∑ q ∈ Q, actualCoefficient A e N hN L R q * LinearSieve.primeDensity q) * singleTestMass A e N hN L R g := by
    rw [rangeStageTestMass_eq_root_sum A e N hN L R Q hQ g]
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [heq, Complex.ofReal_sub, Complex.ofReal_mul, rangeStageTestMass_eq_retained_fused]

end

end Erdos287.PairPrimeMoment
