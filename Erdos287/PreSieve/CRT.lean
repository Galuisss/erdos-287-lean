import Erdos287.PreSieve
import Erdos287.SieveWeights.AffineCRT

/-! Local compatibility for every divisor pair in the actual pre-sieve. -/

namespace Erdos287.IntegerTemplate

open MaynardSieve

variable {k : ℕ} (A : IntegerTemplate k)

theorem primeForm_coprime_preSieve_of_modEq {U n : ℕ}
    (hn : n ≡ 0 [MOD preSieveModulus U A.modulus]) (i : Fin k) :
    (A.primeForm i n).Coprime (preSieveModulus U A.modulus) := by
  obtain ⟨m, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hn
  exact A.primeForm_coprime_preSieve U m i

theorem slope_coprime_of_divisor {q n : ℕ} (i : Fin k)
    (hq : q ∣ A.primeForm i n) : (A.primeSlopes i).Coprime q := by
  have h : (A.primeForm i n).Coprime (A.primeSlopes i) := by
    exact (Nat.coprime_mul_left_add_left 1 (A.primeSlopes i) n).mpr
      (Nat.coprime_one_left _)
  exact h.symm.of_dvd_right hq

theorem coordinate_divisors_coprime {U n : ℕ}
    (hn : n ≡ 0 [MOD preSieveModulus U A.modulus])
    {q r : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hq : q ∣ A.primeForm i n) (hr : r ∣ A.primeForm j n) : q.Coprime r := by
  apply Nat.coprime_of_dvd'
  intro p hp hpq hpr
  have hpi := hpq.trans hq
  have hpj := hpr.trans hr
  have hpd := MaynardSieve.dvd_slope_sub (A.primeSlopes i) (A.primeSlopes j) n p hpi hpj
  have hpD := A.prime_dvd_int_slope_difference_dvd_modulus hp hij hpd
  have hpW := dvd_preSieveModulus_of_dvd A.modulus_pos.ne' hp hpD (U := U)
  have hu : IsUnit p := Nat.coprime_iff_isRelPrime.mp
    (A.primeForm_coprime_preSieve_of_modEq hn i) hpi hpW
  exact isUnit_iff_dvd_one.mp hu

theorem coprimeModuli_of_divisors {U n : ℕ}
    (hn : n ≡ 0 [MOD preSieveModulus U A.modulus]) (q : Fin k → ℕ)
    (hq : ∀ i, q i ∣ A.primeForm i n) :
    CoprimeModuli (preSieveModulus U A.modulus) q := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro hij; exact (hij rfl).elim
    · intro _
      exact ((A.primeForm_coprime_preSieve_of_modEq hn j).of_dvd_left (hq j)).symm
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      exact (A.primeForm_coprime_preSieve_of_modEq hn i).of_dvd_left (hq i)
    · intro hij
      exact A.coordinate_divisors_coprime hn (fun h => hij (congrArg Fin.succ h)) (hq i) (hq j)

noncomputable def divisorPairDensity (U : ℕ) (d e : Fin k → ℕ) : ℝ := by
  classical
  let q := fun i => Nat.lcm (d i) (e i)
  exact if CoprimeModuli (preSieveModulus U A.modulus) q ∧
      ∀ i, (A.primeSlopes i).Coprime (q i)
    then 1 / (preSieveModulus U A.modulus * ∏ i, q i : ℕ) else 0

/-- Every support pair has a genuine CRT main term, including incompatible pairs. -/
theorem preSieve_pairCount_error (U L R : ℕ) (d e : Fin k → ℕ)
    (hLR : L ≤ R) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) :
    |(pairCount A.primeSlopes (Finset.Ioc L R)
        (fun n => n ≡ 0 [MOD preSieveModulus U A.modulus]) d e : ℝ) -
      ((R : ℝ) - L) * A.divisorPairDensity U d e| ≤ 1 := by
  classical
  unfold divisorPairDensity
  dsimp only
  split_ifs with h
  · simpa only [div_eq_mul_inv, one_mul] using
      pairCount_error A.primeSlopes d e (preSieveModulus U A.modulus) 0 L R hLR
        (preSieveModulus_pos U A.modulus) hd he h.2 h.1
  · have hz : pairCount A.primeSlopes (Finset.Ioc L R)
        (fun n => n ≡ 0 [MOD preSieveModulus U A.modulus]) d e = 0 := by
      apply pairCount_eq_zero
      intro n _ hn
      exact h ⟨A.coprimeModuli_of_divisors hn.1 _ hn.2,
        fun i => A.slope_coprime_of_divisor i (hn.2 i)⟩
    simp [hz]

end Erdos287.IntegerTemplate
