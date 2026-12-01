import Erdos287.PairPrimeMoment.Scales

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def sourceWeight {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (r : ℕ) : ℝ :=
  if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
    A.maynardWeight (sieveJointSmallCoefficients A e N hN) r * A.primeIndicator (e (.inl 0)) r else 0

theorem sourceWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (r : ℕ) : 0 ≤ sourceWeight A e N hN r := by
  unfold sourceWeight
  split_ifs
  · exact mul_nonneg (A.maynardWeight_nonneg _ _) (A.primeIndicator_nonneg _ _)
  · exact le_rfl

theorem sum_sourceWeight {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (L R : ℕ) :
    (∑ r ∈ Finset.Ioc L R, sourceWeight A e N hN r) = smallJointPrimeSum A e N hN L R := by
  unfold smallJointPrimeSum IntegerTemplate.singlePrimeMoment
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
  · simp only [sourceWeight, hr, ite_true]
  · simp only [sourceWeight, hr, ite_false, zero_mul]

/-- The actual nonnegative sequence in the second affine form. -/
def sequenceWeight {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (L R m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R, if A.primeForm (e (.inl 1)) r = m then sourceWeight A e N hN r else 0

theorem sequenceWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (L R m : ℕ) : 0 ≤ sequenceWeight A e N hN L R m := by
  exact Finset.sum_nonneg fun r _ ↦ by
    split_ifs
    · exact sourceWeight_nonneg A e N hN r
    · exact le_rfl

theorem sequenceWeight_test_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ (Finset.Ioc L R).image (A.primeForm (e (.inl 1))), sequenceWeight A e N hN L R m * f m) =
      ∑ r ∈ Finset.Ioc L R, sourceWeight A e N hN r * f (A.primeForm (e (.inl 1)) r) := by
  classical
  unfold sequenceWeight
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_eq_single (A.primeForm (e (.inl 1)) r)]
  · simp only [ite_true]
  · intro m hm hne
    exact ite_eq_right hne.symm
  · intro hnot
    exact (hnot (Finset.mem_image.mpr ⟨r, hr, rfl⟩)).elim

theorem sequenceWeight_total_mass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) :
    (∑ m ∈ (Finset.Ioc L R).image (A.primeForm (e (.inl 1))), sequenceWeight A e N hN L R m) =
      smallJointPrimeSum A e N hN L R := by
  simpa only [mul_one, sum_sourceWeight] using sequenceWeight_test_sum A e N hN L R (fun _ ↦ 1)

def rootClasses {k : ℕ} (A : IntegerTemplate k) (j : Fin k) (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a ↦ q ∣ A.primeForm j a)

def rootClassMass {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (L R q : ℕ) : ℝ :=
  ∑ a ∈ rootClasses A (e (.inl 1)) q,
    ∑ r ∈ Finset.Ioc L R, if r ≡ a [MOD q] then sourceWeight A e N hN r else 0

def divisibilityMass {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (L R q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R, if q ∣ A.primeForm (e (.inl 1)) r then sourceWeight A e N hN r else 0

theorem primeForm_modEq {k q a b : ℕ} (A : IntegerTemplate k) (j : Fin k) (hab : a ≡ b [MOD q]) :
    A.primeForm j a ≡ A.primeForm j b [MOD q] := (hab.mul_left _).add_right _

theorem rootClassMass_eq_divisibilityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) {q : ℕ} (hq : 0 < q) :
    rootClassMass A e N hN L R q = divisibilityMass A e N hN L R q := by
  classical
  unfold rootClassMass divisibilityMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hdiv : q ∣ A.primeForm (e (.inl 1)) r
  · rw [if_pos hdiv]
    have hroot : r % q ∈ rootClasses A (e (.inl 1)) q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hq), ?_⟩
      exact ((primeForm_modEq A _ (Nat.mod_modEq r q)).dvd_iff dvd_rfl).mpr hdiv
    rw [Finset.sum_eq_single (r % q)]
    · rw [if_pos (Nat.mod_modEq r q).symm]
    · intro a ha hne
      apply ite_eq_right
      intro hm
      have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      exact hne ((Nat.mod_eq_of_modEq hm ha_lt).symm)
    · exact fun hn ↦ (hn hroot).elim
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro a ha
    apply ite_eq_right
    intro hm
    exact hdiv (((primeForm_modEq A _ hm).dvd_iff dvd_rfl).mpr (Finset.mem_filter.mp ha).2)

/-- The concrete finite root-class distribution discrepancy of the actual weighted prime sequence. -/
def rootClassRemainder {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (L R q : ℕ) : ℝ :=
  rootClassMass A e N hN L R q - LinearSieve.primeDensity q * smallJointPrimeSum A e N hN L R

def smallStageSieve {n : ℕ} (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : BoundingSieve :=
  Selberg.primeSieve (smallStagePrimes N) (fun _ hp ↦ smallStagePrimes_prime hp)
    (fun _ hp ↦ smallStagePrimes_odd_M26 hN hp)
    ((Finset.Ioc L R).image (A.primeForm (e (.inl 1))))
    (sequenceWeight A e N (one_lt_of_M26_quarter_le hN) L R)
    (sequenceWeight_nonneg A e N (one_lt_of_M26_quarter_le hN) L R)
    (smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R)

theorem smallStageSieve_primeFactors {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (smallStageSieve A e N hN L R).prodPrimes.primeFactors = smallStagePrimes N :=
  Selberg.primeSieve_primeFactors _ _ _ _ _ _ _

end

end Erdos287.PairPrimeMoment
