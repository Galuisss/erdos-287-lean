import Erdos287.RoughMoebius.SmallPrimeProduct
import Erdos287.RoughMoebius.ForbiddenPrimes

/-! Closing the actual Euler product for the excluded small primes and modulus factors. -/

noncomputable section

open Real Finset

namespace Erdos287.RoughMoebius

lemma primeProduct_antitone (P : Finset ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) :
    primeProduct P τ ≤ primeProduct P σ := by
  have hτ : 0 < τ := hσ.trans_le hστ
  have hsσ := hasSum_smoothWeight P hσ
  have hsτ := hasSum_smoothWeight P hτ
  have hpoint : ∀ n, smoothWeight P τ n ≤ smoothWeight P σ n := by
    intro n
    by_cases hm : n ∈ Nat.factoredNumbers P
    · simp only [smoothWeight, hm, reduceIte]
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm.1
      exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hστ)
    · simp [smoothWeight, hm]
  calc _ = ∑' n, smoothWeight P τ n := hsτ.tsum_eq.symm
       _ ≤ ∑' n, smoothWeight P σ n := hsτ.summable.tsum_le_tsum hpoint hsσ.summable
       _ = _ := hsσ.tsum_eq

/-- The source's explicit Euler-product loss, with the actual divisor count of `r`. -/
theorem forbidden_primeProduct_bound {w σ : ℝ} {r : ℕ} (hw : Real.exp 2 ≤ w) (hr : r ≠ 0)
    (hσ : 1 - 1 / Real.log w ≤ σ) :
    primeProduct (forbiddenPrimes w r) σ ≤
      1000000 * (r.divisors.card : ℝ) ^ 2 * (2 + Real.log w) ^ 20 := by
  have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans hw
  have hlw := log_cutoff_ge_two hw
  have hα : 1 / Real.log w ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlw
  have hσ0 : 0 < 1 - 1 / Real.log w := by linarith
  have hSmall := small_primeProduct_bound hw (smallPrimes w)
    (fun p hp ↦ smallPrimes_prime hp) (fun p hp ↦ smallPrimes_le hw0 hp)
  have hExtra := primeFactors_primeProduct_bound hr (σ := 1 - 1 / Real.log w) (by linarith)
  have hPower : (1 + Real.log w) ^ 18 ≤ (2 + Real.log w) ^ 20 := by
    calc _ ≤ (2 + Real.log w) ^ 18 := pow_le_pow_left₀ (by linarith) (by linarith) _
         _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 + Real.log w) (by decide : 18 ≤ 20)
  calc
    _ ≤ primeProduct (forbiddenPrimes w r) (1 - 1 / Real.log w) :=
      primeProduct_antitone _ hσ0 hσ
    _ ≤ primeProduct (smallPrimes w) (1 - 1 / Real.log w) *
        primeProduct r.primeFactors (1 - 1 / Real.log w) := primeProduct_union_le _ _ hσ0
    _ ≤ (64 * (1 + Real.log w) ^ 18) * (r.divisors.card : ℝ) ^ 2 :=
      mul_le_mul hSmall hExtra (primeProduct_pos _ hσ0).le (by positivity)
    _ = (64 * (r.divisors.card : ℝ) ^ 2) * (1 + Real.log w) ^ 18 := by ring
    _ ≤ (1000000 * (r.divisors.card : ℝ) ^ 2) * (2 + Real.log w) ^ 20 := by
      apply mul_le_mul _ hPower (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 1000000) (sq_nonneg _)

end Erdos287.RoughMoebius
