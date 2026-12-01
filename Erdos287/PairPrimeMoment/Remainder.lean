import Erdos287.PairPrimeMoment.Pointwise
import Erdos287.LinearSieve.FactorableBridge

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve LinearSieve

attribute [local irreducible] sieveDimension M26

/-- The signed, fully finite distribution functional for the constructed two-stage weight. -/
def distributionRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q *
    rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q

theorem twoStageMoment_eq_rootClasses {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    twoStageMoment A e N hN L R =
      ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q *
        rootClassMass A e N (one_lt_of_M26_quarter_le hN) L R q := by
  unfold twoStageMoment
  have hm (r : ℕ) : 0 < A.primeForm (e (.inl 1)) r :=
    (Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)
  simp_rw [actualUpperWeight_expansion A e N hN L R (hm _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [rootClassMass_eq_divisibilityMass A e N _ L R (actualCarrier_pos A e N hN L R hq)]
  unfold divisibilityMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hdiv : q ∣ A.primeForm (e (.inl 1)) r <;> simp only [hdiv, ite_true, ite_false, mul_zero] <;> ring

/-- Exact separation of the density model and the actual signed root-class discrepancy. -/
theorem twoStageMoment_eq_main_add_remainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    twoStageMoment A e N hN L R =
      smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R * actualTwoStageMain A e N hN L R +
        distributionRemainder A e N hN L R := by
  rw [twoStageMoment_eq_rootClasses, ← actualCoefficient_main A e N hN L R]
  unfold distributionRemainder rootClassRemainder
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Each root label retains the complete BFM divisor-pair constraints and the true prime indicator. -/
def divisorRootCount {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ)
    (d f : Fin sieveDimension → ℕ) : ℝ :=
  pairSum A.primeSlopes (Finset.Ioc L R)
    (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] ∧ q ∣ A.primeForm (e (.inl 1)) r)
    (A.primeIndicator (e (.inl 0))) d f

theorem divisibilityMass_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R q : ℕ) :
    divisibilityMass A e N hN L R q =
      ∑ d ∈ (sieveJointSmallCoefficients A e N hN).support,
        ∑ f ∈ (sieveJointSmallCoefficients A e N hN).support,
          sieveJointSmallCoefficients A e N hN d * sieveJointSmallCoefficients A e N hN f *
            divisorRootCount A e L R q d f := by
  classical
  have he := sum_squareWeight A.primeSlopes (sieveJointSmallCoefficients A e N hN) (Finset.Ioc L R)
    (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] ∧ q ∣ A.primeForm (e (.inl 1)) r)
    (A.primeIndicator (e (.inl 0)))
  unfold divisorRootCount
  rw [← he]
  unfold divisibilityMass
  apply Finset.sum_congr rfl
  intro r _
  unfold sourceWeight IntegerTemplate.maynardWeight
  by_cases hw : r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] <;>
    by_cases hq : q ∣ A.primeForm (e (.inl 1)) r <;> simp [hw, hq, mul_comm]

theorem rootClassRemainder_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) {q : ℕ} (hq : 0 < q) :
    rootClassRemainder A e N hN L R q =
      (∑ d ∈ (sieveJointSmallCoefficients A e N hN).support,
        ∑ f ∈ (sieveJointSmallCoefficients A e N hN).support,
          sieveJointSmallCoefficients A e N hN d * sieveJointSmallCoefficients A e N hN f *
            divisorRootCount A e L R q d f) -
      LinearSieve.primeDensity q * smallJointPrimeSum A e N hN L R := by
  rw [rootClassRemainder, rootClassMass_eq_divisibilityMass A e N hN L R hq, divisibilityMass_eq_divisorPairs]

theorem actualCoefficient_support_scale {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualCoefficient A e N hN L R q ≠ 0) : (q : ℝ) ≤ N ^ DispersionExponents.sieveLevel :=
  LinearSieve.twoStageCoefficient_support_M26 _ _ (fun _ hp ↦ largeStagePrimes_prime hp) _ hN hq

end

end Erdos287.PairPrimeMoment
