import Erdos287.Selberg.SubsetMoments

/-! Exact full Selberg mass and its logarithmic first moment. -/

namespace Erdos287.Selberg

noncomputable section

open Finset Real

def fullDenominator (S : BoundingSieve) : ℝ :=
  ∑ d ∈ S.prodPrimes.divisors, S.selbergTerms d

def survivalProduct (S : BoundingSieve) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)

theorem selbergTerm_prime (S : BoundingSieve) {p : ℕ} (hp : p.Prime) :
    S.selbergTerms p = S.nu p * (1 - S.nu p)⁻¹ := by
  simp [BoundingSieve.selbergTerms_apply, hp.primeFactors]

theorem fullDenominator_eq (S : BoundingSieve) :
    fullDenominator S = (survivalProduct S)⁻¹ := by
  rw [fullDenominator,
    ← S.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree S.prodPrimes_squarefree]
  rw [survivalProduct, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpP := Nat.dvd_of_mem_primeFactors hp
  have hn := S.nu_lt_one_of_prime p hpp hpP
  rw [selbergTerm_prime S hpp]
  field_simp
  <;> ring

theorem fullDenominator_pos (S : BoundingSieve) : 0 < fullDenominator S := by
  apply sum_pos
  · intro d hd
    exact S.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
  · exact ⟨1, Nat.one_mem_divisors.mpr S.prodPrimes_ne_zero⟩

theorem survivalProduct_pos (S : BoundingSieve) : 0 < survivalProduct S := by
  apply prod_pos
  intro p hp
  have hn := S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  linarith

theorem logarithmic_first_moment (S : BoundingSieve) :
    (∑ d ∈ S.prodPrimes.divisors, S.selbergTerms d * log (d : ℝ)) =
      fullDenominator S * ∑ p ∈ S.prodPrimes.primeFactors, S.nu p * log (p : ℝ) := by
  have hsubs : (∑ d ∈ S.prodPrimes.divisors, S.selbergTerms d * log (d : ℝ)) =
      ∑ T ∈ S.prodPrimes.primeFactors.powerset,
        (∏ p ∈ T, S.selbergTerms p) * ∑ p ∈ T, log (p : ℝ) := by
    rw [← Nat.divisors_filter_squarefree_of_squarefree S.prodPrimes_squarefree,
      Nat.sum_divisors_filter_squarefree S.prodPrimes_ne_zero, Nat.factors_eq]
    apply sum_congr rfl
    intro T hT
    have hTP := mem_powerset.mp hT
    rw [T.prod_val]
    change S.selbergTerms (∏ p ∈ T, p) * log ((∏ p ∈ T, p : ℕ) : ℝ) = _
    rw [S.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors _ T hTP, Nat.cast_prod,
      log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (hTP hp)).ne_zero)]
  rw [hsubs, subset_first_moment]
  have hfull : (∏ p ∈ S.prodPrimes.primeFactors, (1 + S.selbergTerms p)) = fullDenominator S :=
    S.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree S.prodPrimes_squarefree
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpP := Nat.dvd_of_mem_primeFactors hp
  have hn := S.nu_lt_one_of_prime p hpp hpP
  have hlocal : S.selbergTerms p = S.nu p * (1 + S.selbergTerms p) := by
    rw [selbergTerm_prime S hpp]
    field_simp
    <;> ring
  rw [← hfull, ← mul_prod_erase _ _ hp]
  convert congrArg (fun q : ℝ => q * log (p : ℝ) *
    ∏ q ∈ S.prodPrimes.primeFactors.erase p, (1 + S.selbergTerms q)) hlocal using 1 <;> ring

end

end Erdos287.Selberg
