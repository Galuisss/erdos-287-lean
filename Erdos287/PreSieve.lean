import Erdos287.CommonScale
import Erdos287.TemplateBounds
import Erdos287.SieveWeights.Weights
import Mathlib.NumberTheory.Primorial

/-! The concrete pre-sieve modulus and its fixed-parameter budget. -/

namespace Erdos287

def preSievePrimes (U D : ℕ) : Finset ℕ := Nat.primesLE U ∪ D.primeFactors

def preSieveModulus (U D : ℕ) : ℕ := ∏ p ∈ preSievePrimes U D, p

theorem prime_of_mem_preSievePrimes {U D p : ℕ} (hp : p ∈ preSievePrimes U D) :
    p.Prime := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact Nat.prime_of_mem_primesLE hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem preSieveModulus_pos (U D : ℕ) : 0 < preSieveModulus U D := by
  exact Finset.prod_pos fun p hp => (prime_of_mem_preSievePrimes hp).pos

theorem preSieveModulus_squarefree (U D : ℕ) : Squarefree (preSieveModulus U D) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (prime_of_mem_preSievePrimes hp).squarefree
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (prime_of_mem_preSievePrimes hp)
    (prime_of_mem_preSievePrimes hq)).mpr hpq

theorem dvd_preSieveModulus_of_small_prime {U D p : ℕ} (hp : p.Prime) (hpU : p ≤ U) :
    p ∣ preSieveModulus U D :=
  Finset.dvd_prod_of_mem _ (Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpU, hp⟩))

theorem dvd_preSieveModulus_of_dvd {U D p : ℕ} (hD : D ≠ 0) (hp : p.Prime)
    (hpD : p ∣ D) : p ∣ preSieveModulus U D :=
  Finset.dvd_prod_of_mem _
    (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpD, hD⟩))

theorem preSieveModulus_le (U D : ℕ) (hD : 0 < D) :
    preSieveModulus U D ≤ D * 4 ^ U := by
  have hprod := Finset.prod_union_inter (s₁ := Nat.primesLE U)
    (s₂ := D.primeFactors) (f := fun p : ℕ => p)
  have hpos : 1 ≤ ∏ p ∈ Nat.primesLE U ∩ D.primeFactors, p := by
    apply Nat.succ_le_of_lt
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1).pos
  calc
    preSieveModulus U D ≤ preSieveModulus U D *
        (∏ p ∈ Nat.primesLE U ∩ D.primeFactors, p) := Nat.le_mul_of_pos_right _ hpos
    _ = (∏ p ∈ Nat.primesLE U, p) * (∏ p ∈ D.primeFactors, p) := hprod
    _ ≤ 4 ^ U * D := Nat.mul_le_mul
      (by simpa [← primorial_eq_prod_primesLE] using primorial_le_four_pow U)
      (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))
    _ = D * 4 ^ U := Nat.mul_comm _ _

def preSieveCutoff (k : ℕ) : ℕ := 2 ^ (2 * k ^ 6)

private theorem preSieve_polynomial_budget {k : ℕ} (hk : 26 ≤ k) :
    k ^ 10 ≤ preSieveCutoff k ∧ k ≤ preSieveCutoff k ∧ 1000 ≤ preSieveCutoff k := by
  have hkpos : 0 < k := by omega
  have hk5 : 10 ≤ k ^ 5 := by
    calc
      10 ≤ 2 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hexp : 10 * k ≤ 2 * k ^ 6 := by
    nlinarith [show k ^ 5 * k = k ^ 6 by ring]
  have hkpow : k ^ 10 ≤ preSieveCutoff k := by
    calc
      k ^ 10 ≤ (2 ^ k) ^ 10 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = 2 ^ (k * 10) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hkpow, ?_, ?_⟩
  · have h : k ≤ k ^ 10 := by
      simpa using Nat.pow_le_pow_right hkpos (by decide : 1 ≤ 10)
    exact h.trans hkpow
  · have hk6 : 5 ≤ k ^ 6 := by
      calc
        5 ≤ 2 ^ 6 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    exact (by norm_num : 1000 ≤ 2 ^ 10).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- The actual pre-sieve has the fixed-parameter logarithmic budget used at `M26`. -/
theorem log_preSieve_budget {k D : ℕ} (hk : 26 ≤ k) (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (k ^ 10)) :
    Real.log ((10 : ℝ) ^ 100 * D * preSieveModulus (preSieveCutoff k) D * k) ≤
      (2 : ℝ) ^ (3 * k ^ 6) := by
  have hkpos : 0 < k := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hkpos' : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hWpos : (0 : ℝ) < preSieveModulus (preSieveCutoff k) D := by
    exact_mod_cast preSieveModulus_pos (preSieveCutoff k) D
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog10 : Real.log 10 ≤ 10 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have he : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [he, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlogD : Real.log D ≤ (k ^ 10 : ℕ) := by
    have h := Real.log_le_log hDpos (show (D : ℝ) ≤ (2 : ℝ) ^ (k ^ 10) by
      exact_mod_cast hDbound)
    rw [Real.log_pow] at h
    exact h.trans (by nlinarith [show (0 : ℝ) ≤ (k ^ 10 : ℕ) by positivity])
  have hlogW : Real.log (preSieveModulus (preSieveCutoff k) D) ≤
      Real.log D + 2 * (preSieveCutoff k : ℝ) := by
    have h := Real.log_le_log hWpos
      (show (preSieveModulus (preSieveCutoff k) D : ℝ) ≤ D * (4 : ℝ) ^ preSieveCutoff k by
        exact_mod_cast preSieveModulus_le (preSieveCutoff k) D hD)
    rw [Real.log_mul hDpos.ne' (by positivity), Real.log_pow] at h
    exact h.trans (by nlinarith [show (0 : ℝ) ≤ preSieveCutoff k by positivity])
  have hlogk : Real.log k ≤ k := Real.log_le_self hkpos'.le
  obtain ⟨hpoly, hkU, hconst⟩ := preSieve_polynomial_budget hk
  have hpoly' : ((k ^ 10 : ℕ) : ℝ) ≤ preSieveCutoff k := by exact_mod_cast hpoly
  have hkU' : (k : ℝ) ≤ preSieveCutoff k := by exact_mod_cast hkU
  have hconst' : (1000 : ℝ) ≤ preSieveCutoff k := by exact_mod_cast hconst
  have hsmall : Real.log ((10 : ℝ) ^ 100 * D * preSieveModulus (preSieveCutoff k) D * k) ≤
      8 * (preSieveCutoff k : ℝ) := by
    rw [Real.log_mul (by positivity) hkpos'.ne',
      Real.log_mul (by positivity) hWpos.ne', Real.log_mul (by positivity) hDpos.ne',
      Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hk6 : 3 ≤ k ^ 6 := by
    calc
      3 ≤ 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  apply hsmall.trans
  have hcast : (preSieveCutoff k : ℝ) = (2 : ℝ) ^ (2 * k ^ 6) := by
    unfold preSieveCutoff
    norm_cast
  rw [hcast, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

theorem primeSlopes_dvd_modulus (i : Fin k) : A.primeSlopes i ∣ A.modulus :=
  Nat.div_dvd_of_dvd (A.point_dvd_modulus i)

theorem slope_difference_identity (i j : Fin k) :
    A.point i * A.point j * (A.primeSlopes i - A.primeSlopes j) =
      A.modulus * (A.point j - A.point i) := by
  have hi : A.point i * A.primeSlopes i = A.modulus :=
    Nat.mul_div_cancel' (A.point_dvd_modulus i)
  have hj : A.point j * A.primeSlopes j = A.modulus :=
    Nat.mul_div_cancel' (A.point_dvd_modulus j)
  calc
    _ = A.point j * (A.point i * A.primeSlopes i) -
        A.point i * (A.point j * A.primeSlopes j) := by
      rw [Nat.mul_sub_left_distrib]
      congr 1 <;> ring
    _ = _ := by rw [hi, hj, Nat.mul_sub_left_distrib]; congr 1 <;> ring

theorem prime_dvd_slope_difference_dvd_modulus {p : ℕ} (hp : p.Prime)
    {i j : Fin k} (hij : i < j) (hpd : p ∣ A.primeSlopes i - A.primeSlopes j) :
    p ∣ A.modulus := by
  have hm : p ∣ A.modulus * (A.point j - A.point i) := by
    rw [← A.slope_difference_identity i j]
    exact dvd_mul_of_dvd_right hpd _
  rcases hp.dvd_mul.mp hm with h | h
  · exact h
  · exact h.trans (A.edgeDifference_dvd_modulus hij)

theorem prime_dvd_int_slope_difference_dvd_modulus {p : ℕ} (hp : p.Prime)
    {i j : Fin k} (hij : i ≠ j)
    (hpd : (p : ℤ) ∣ (A.primeSlopes i : ℤ) - A.primeSlopes j) : p ∣ A.modulus := by
  have hi : (A.point i : ℤ) * A.primeSlopes i = A.modulus := by
    exact_mod_cast Nat.mul_div_cancel' (A.point_dvd_modulus i)
  have hj : (A.point j : ℤ) * A.primeSlopes j = A.modulus := by
    exact_mod_cast Nat.mul_div_cancel' (A.point_dvd_modulus j)
  have hid : (A.point i : ℤ) * A.point j *
      ((A.primeSlopes i : ℤ) - A.primeSlopes j) =
      A.modulus * ((A.point j : ℤ) - A.point i) := by
    calc
      _ = (A.point i * A.primeSlopes i : ℤ) * A.point j -
          (A.point j * A.primeSlopes j : ℤ) * A.point i := by ring
      _ = _ := by rw [hi, hj]; ring
  have hm : (p : ℤ) ∣ A.modulus * ((A.point j : ℤ) - A.point i) := by
    rw [← hid]
    exact dvd_mul_of_dvd_right hpd _
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hm with h | h
  · exact_mod_cast h
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h' : p ∣ A.point j - A.point i := by
        exact_mod_cast (show (p : ℤ) ∣ ((A.point j - A.point i : ℕ) : ℤ) by
          rwa [Int.natCast_sub (A.increasing hlt).le])
      exact h'.trans (A.edgeDifference_dvd_modulus hlt)
    · have h' : (p : ℤ) ∣ (A.point i : ℤ) - A.point j := by
        simpa only [neg_sub] using dvd_neg.mpr h
      have h'' : p ∣ A.point i - A.point j := by
        exact_mod_cast (show (p : ℤ) ∣ ((A.point i - A.point j : ℕ) : ℤ) by
          rwa [Int.natCast_sub (A.increasing hlt).le])
      exact h''.trans (A.edgeDifference_dvd_modulus hlt)

theorem primeForm_coprime_preSieve (U m : ℕ) (i : Fin k) :
    (A.primeForm i (preSieveModulus U A.modulus * m)).Coprime
      (preSieveModulus U A.modulus) := by
  unfold primeForm
  have heq : A.modulus / A.point i * (preSieveModulus U A.modulus * m) =
      preSieveModulus U A.modulus * (A.modulus / A.point i * m) := by ring
  rw [heq]
  exact (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)

theorem common_scale_preSieve_bound (hk : 26 ≤ k)
    (hD : A.modulus ≤ 2 ^ (k ^ 10)) {v : ℝ}
    (hv : (2 : ℝ) ^ (1024 * k ^ 8 - 3) ≤ v) :
    (2 : ℝ) ^ (k ^ 8 + 4) *
      (Real.log ((10 : ℝ) ^ 100 * A.modulus *
        preSieveModulus (preSieveCutoff k) A.modulus * k) + Real.log (2 + v)) ≤
      v ^ (1 / 1000 : ℝ) :=
  common_scale_bound_of_dyadic_lower k hk hv
    (log_preSieve_budget hk A.modulus_pos hD)

end IntegerTemplate

end Erdos287
