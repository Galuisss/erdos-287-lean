import Erdos287.RootDistributionReduction.MangoldtRanges

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

def divisorRootTest {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (T : Finset ℕ) (q : ℕ) (d f : Fin k → ℕ) (g : ℕ → ℝ) : ℝ :=
  pairSum A.primeSlopes T
    (fun r ↦ r ≡ 0 [MOD preSieveModulus U A.modulus] ∧ q ∣ A.primeForm j r) g d f

theorem finiteRootMass_maynard_eq_divisorPairs {k : ℕ} (A : IntegerTemplate k)
    (lam : (Fin k → ℕ) →₀ ℝ) (U : ℕ) (j : Fin k) (T : Finset ℕ)
    (g : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    finiteRootMass A j T (fun r ↦
      (if r ≡ 0 [MOD preSieveModulus U A.modulus] then A.maynardWeight lam r else 0) * g r) q =
      ∑ d ∈ lam.support, ∑ f ∈ lam.support, lam d * lam f * divisorRootTest A U j T q d f g := by
  classical
  rw [finiteRootMass_eq_divisibility A j T _ hq]
  have he := sum_squareWeight A.primeSlopes lam T
    (fun r ↦ r ≡ 0 [MOD preSieveModulus U A.modulus] ∧ q ∣ A.primeForm j r) g
  unfold divisorRootTest
  rw [← he]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hw : r ≡ 0 [MOD preSieveModulus U A.modulus] <;>
    by_cases hdiv : q ∣ A.primeForm j r <;>
    simp only [hw, hdiv, and_self, and_false, false_and, ite_true, ite_false,
      zero_mul, mul_zero, IntegerTemplate.maynardWeight, mul_comm]

theorem sum_rotate_three {α β γ K : Type*} [AddCommMonoid K]
    (S : Finset α) (T : Finset β) (Q : Finset γ) (f : α → β → γ → K) :
    (∑ d ∈ S, ∑ e ∈ T, ∑ q ∈ Q, f d e q) = ∑ q ∈ Q, ∑ d ∈ S, ∑ e ∈ T, f d e q := by
  calc
    _ = ∑ d ∈ S, ∑ q ∈ Q, ∑ e ∈ T, f d e q := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

attribute [local irreducible] sieveDimension M26

theorem rootTestMass_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    rootTestMass A e N hN L R g q =
      ∑ d ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support,
        ∑ f ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support,
          sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) d *
            sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) f *
              divisorRootTest A (preSieveCutoff sieveDimension) (e (.inl 1)) (Finset.Ioc L R) q d f g :=
  finiteRootMass_maynard_eq_divisorPairs A _ _ _ _ _ hq

def rangeLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (Q : Finset ℕ) : Finset (DivisorLabel sieveDimension) :=
  ((sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support ×ˢ
    (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support) ×ˢ Q

def rootLabelTest {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R : ℕ) (x : DivisorLabel sieveDimension) (g : ℕ → ℝ) : ℝ :=
  divisorRootTest A (preSieveCutoff sieveDimension) (e (.inl 1)) (Finset.Ioc L R) x.2 x.1.1 x.1.2 g -
    LinearSieve.primeDensity x.2 *
      divisorRootTest A (preSieveCutoff sieveDimension) (e (.inl 1)) (Finset.Ioc L R) 1 x.1.1 x.1.2 g

/-- All BFM labels remain explicit for every test function and every positive
subcarrier, including the three actual distribution ranges. -/
theorem distributionRange_eq_divisorLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (g : ℕ → ℝ) :
    (∑ q ∈ Q, actualCoefficient A e N hN L R q *
      (rootTestMass A e N hN L R g q - LinearSieve.primeDensity q * singleTestMass A e N hN L R g)) =
      ∑ x ∈ rangeLabels A e N hN Q, labelCoefficient A e N hN L R x * rootLabelTest A e L R x g := by
  classical
  rw [← rootTestMass_one A e N hN L R]
  unfold rangeLabels labelCoefficient rootLabelTest
  simp only [Finset.sum_product]
  conv_rhs => rw [sum_rotate_three]
  apply Finset.sum_congr rfl
  intro q hq
  rw [rootTestMass_eq_divisorPairs A e N hN L R g (hQ q hq),
    rootTestMass_eq_divisorPairs A e N hN L R g (by omega : 0 < (1 : ℕ))]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro f hf
  ring

theorem mangoldtRangeRemainder_eq_divisorLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) :
    mangoldtRangeRemainder A e N hN L R Q =
      ∑ x ∈ rangeLabels A e N hN Q, labelCoefficient A e N hN L R x *
        rootLabelTest A e L R x (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) :=
  distributionRange_eq_divisorLabels A e N hN L R Q hQ _

end

end Erdos287.PairPrimeMoment
