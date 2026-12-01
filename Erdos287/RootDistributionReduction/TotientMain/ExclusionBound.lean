import Erdos287.RootDistributionReduction.TotientMain.PrimeExclusion

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients ZeroMomentMellin SinglePrimeMoment EulerFactors Finset

theorem two_pow_primeFactors_card_le_self {q : ℕ} (hq : q ≠ 0) :
    (2 : ℕ) ^ q.primeFactors.card ≤ q := by
  calc
    _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

theorem excludedPrimes_card_log_le {W q : ℕ} (hq : q ≠ 0) :
    ((excludedPrimes W q).card : ℝ) * Real.log 2 ≤ Real.log q := by
  classical
  have hcard : (excludedPrimes W q).card ≤ q.primeFactors.card := by
    rw [excludedPrimes, card_subtype]
    exact card_filter_le _ _
  have hpow : (2 : ℝ) ^ q.primeFactors.card ≤ q := by
    exact_mod_cast two_pow_primeFactors_card_le_self hq
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ q.primeFactors.card) hpow
  rw [Real.log_pow] at hlog
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans hlog

theorem exclusion_reciprocal_sum_le {n W q : ℕ} (hq : q ≠ 0) {y : ℝ}
    (hy : 1 < y) (hprimes : ∀ p ∈ excludedPrimes W q, y ≤ (p : ℝ)) :
    (∑ p ∈ excludedPrimes W q, 3 * n / ((p : ℝ) - 1)) ≤
      3 * n * Real.log q / ((y - 1) * Real.log 2) := by
  classical
  have hcard := excludedPrimes_card_log_le (W := W) hq
  calc
    _ ≤ ∑ _p ∈ excludedPrimes W q, 3 * (n : ℝ) / (y - 1) := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [hprimes p hp])
    _ = ((excludedPrimes W q).card : ℝ) * (3 * n / (y - 1)) := by simp
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : 0 < (y - 1) * Real.log 2)).mpr
      have h := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 3 * (n : ℝ) by positivity)
      field_simp
      nlinarith only [h]

/-- Whole-frequency stability under excluding actual large prime divisors. -/
theorem eulerProduct_large_prime_exclusion_error {n W q : ℕ} {N y : ℝ}
    (hN : 1 < N) (hv : 1 ≤ Real.log N) (hq : q ≠ 0) (hy : 1 < y)
    (hprimes : ∀ p ∈ excludedPrimes W q, y ≤ (p : ℝ))
    (hsmall : 3 * n * Real.log q / ((y - 1) * Real.log 2) ≤ 1) (s t : Fin n → ℝ) :
    ‖eulerProduct W N s t - eulerProduct (W * q) N s t‖ ≤
      (6 * n * Real.log q / ((y - 1) * Real.log 2)) * (1 + Real.log N) ^ (12 * n) := by
  let a := ∑ p ∈ excludedPrimes W q, 3 * (n : ℝ) / ((p : ℝ) - 1)
  have ha : 0 ≤ a := sum_nonneg fun p _ ↦ by
    have hp : (1 : ℝ) < p := by exact_mod_cast p.property.1.one_lt
    positivity
  have hab := exclusion_reciprocal_sum_le (n := n) hq hy hprimes
  have hae : Real.exp a - 1 ≤ 2 * a := by
    have h := Real.abs_exp_sub_one_le (x := a) (by rw [abs_of_nonneg ha]; exact hab.trans hsmall)
    rw [abs_of_nonneg ha] at h
    exact (le_abs_self _).trans h
  apply (eulerProduct_exclusion_error hN hv hq s t).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2 * a := hae
    _ ≤ _ := (mul_le_mul_of_nonneg_left hab (by norm_num)).trans_eq (by ring)

end

end Erdos287.PairPrimeMoment.TotientMain
