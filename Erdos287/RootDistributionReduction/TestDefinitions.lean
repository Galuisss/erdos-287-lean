import Erdos287.PairPrimeMoment.Remainder

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def finiteRootMass {k : ℕ} (A : IntegerTemplate k) (j : Fin k) (T : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ rootClasses A j q, ∑ r ∈ T, if r ≡ a [MOD q] then w r else 0

theorem finiteRootMass_eq_divisibility {k : ℕ} (A : IntegerTemplate k) (j : Fin k)
    (T : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    finiteRootMass A j T w q = ∑ r ∈ T, if q ∣ A.primeForm j r then w r else 0 := by
  classical
  unfold finiteRootMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hdiv : q ∣ A.primeForm j r
  · rw [ite_eq_left hdiv]
    have hroot : r % q ∈ rootClasses A j q := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt r hq), ((primeForm_modEq A j (Nat.mod_modEq r q)).dvd_iff dvd_rfl).mpr hdiv⟩
    rw [Finset.sum_eq_single (r % q)]
    · exact ite_eq_left (Nat.mod_modEq r q).symm
    · intro a ha hne
      apply ite_eq_right
      intro hm
      exact hne (Nat.mod_eq_of_modEq hm (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)).symm
    · exact fun hn ↦ (hn hroot).elim
  · rw [ite_eq_right hdiv]
    apply Finset.sum_eq_zero
    intro a ha
    apply ite_eq_right
    intro hm
    exact hdiv (((primeForm_modEq A j hm).dvd_iff dvd_rfl).mpr (Finset.mem_filter.mp ha).2)

attribute [local irreducible] sieveDimension M26

def baseSieveWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (r : ℕ) : ℝ :=
  if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
    A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r else 0

theorem baseSieveWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (r : ℕ) :
    0 ≤ baseSieveWeight A e N hN r := ite_nonneg (A.maynardWeight_nonneg _ _) le_rfl

def singleTestMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R, baseSieveWeight A e N hN r * f r

def rootTestMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  finiteRootMass A (e (.inl 1)) (Finset.Ioc L R) (fun r ↦ baseSieveWeight A e N hN r * f r) q

def stageTestMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R, baseSieveWeight A e N hN r * f r * actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r)

def distributionTest {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q *
    (rootTestMass A e N hN L R f q - LinearSieve.primeDensity q * singleTestMass A e N hN L R f)

end

end Erdos287.PairPrimeMoment
