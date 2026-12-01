import Erdos287.Selberg.Threshold

/-! A concrete bounding sieve with the prime density `1 / (p - 1)`. -/

namespace Erdos287.Selberg

noncomputable section

open Finset

def primeDensity : ArithmeticFunction ℝ :=
  .prodPrimeFactors (fun p => 1 / ((p : ℝ) - 1))

theorem primeDensity_prime {p : ℕ} (hp : p.Prime) : primeDensity p = 1 / ((p : ℝ) - 1) := by
  simp [primeDensity, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

theorem primeDensity_multiplicative : primeDensity.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

def primeSieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hP3 : ∀ p ∈ P, 3 ≤ p)
    (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X : ℝ) : BoundingSieve where
  support := A
  prodPrimes := ∏ p ∈ P, p
  prodPrimes_squarefree := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => by
      change IsRelPrime p q
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
    (fun p hp => (hP p hp).squarefree)
  weights := w
  weights_nonneg := hw
  totalMass := X
  nu := primeDensity
  nu_mult := primeDensity_multiplicative
  nu_pos_of_prime := by
    intro p hp hpP
    have hprod : (∏ p ∈ P, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'
    have hfac : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP
    have hp_mem : p ∈ P := by
      rw [← hfac]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hprod⟩
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP3 p hp_mem
    rw [primeDensity_prime hp]
    exact div_pos (by norm_num) (by linarith)
  nu_lt_one_of_prime := by
    intro p hp hpP
    have hprod : (∏ p ∈ P, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'
    have hfac : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP
    have hp_mem : p ∈ P := by
      rw [← hfac]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hprod⟩
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP3 p hp_mem
    rw [primeDensity_prime hp]
    exact (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr (by linarith)

theorem primeSieve_primeFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hP3 : ∀ p ∈ P, 3 ≤ p) (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X : ℝ) :
    (primeSieve P hP hP3 A w hw X).prodPrimes.primeFactors = P := Nat.primeFactors_prod hP

theorem primeSieve_main_M26 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hP3 : ∀ p ∈ P, 3 ≤ p) (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X : ℝ)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hPu : ∀ p ∈ P, p ≤ Mertens.smallSieveCutoff N) :
    let S := primeSieve P hP hP3 A w hw X
    (∑ d ∈ S.prodPrimes.divisors, expandedCoefficient S (smallPrimeLevel N) d *
      primeDensity d) ≤ (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))) / (1 - (1 / (10 : ℝ) ^ 9)) := by
  let S := primeSieve P hP hP3 A w hw X
  have hfac : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod hP
  have hmean := smallPrime_main_M26 S hN (by simpa only [hfac] using hPu)
    (fun p hp => primeDensity_prime (Nat.prime_of_mem_primeFactors hp))
  have hsurv : survivalProduct S = ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [survivalProduct, hfac]
    apply prod_congr rfl
    intro p hp
    change 1 - primeDensity p = _
    rw [primeDensity_prime (hP p hp)]
  rw [hsurv] at hmean
  exact hmean

end

end Erdos287.Selberg
