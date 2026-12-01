import Erdos287.RoughMoebius.EulerBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! Explicit Euler products over primes bounded by a real cutoff. -/

noncomputable section

open Real Finset

namespace Erdos287.RoughMoebius

lemma log_cutoff_ge_two {w : ℝ} (hw : Real.exp 2 ≤ w) : (2 : ℝ) ≤ Real.log w := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hw

lemma large_prime_logFactor_le {w : ℝ} (hw : 0 < Real.log w) {p : ℕ}
    (hp : p.Prime) (hpw : (p : ℝ) ≤ w) (hp7 : 7 ≤ p) :
    -Real.log (1 - (p : ℝ) ^ (-(1 - 1 / Real.log w))) ≤ 2 * Real.exp 1 / p := by
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : (p : ℝ) ^ (-(1 - 1 / Real.log w)) ≤ Real.exp 1 / p := by
    rw [show -(1 - 1 / Real.log w) = 1 / Real.log w - 1 by ring,
      Real.rpow_sub hppos, Real.rpow_one]
    exact div_le_div_of_nonneg_right (small_prime_rpow_le_exp hw hp.pos hpw) p.cast_nonneg
  have hhalf : Real.exp 1 / p ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hppos).mpr
    have hp7' : (7 : ℝ) ≤ p := by exact_mod_cast hp7
    linarith [Real.exp_one_lt_three]
  apply (neg_log_one_sub_le_two_mul (Real.rpow_nonneg p.cast_nonneg _) (hpow.trans hhalf)).trans
  have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
  simpa [mul_div_assoc] using h

lemma large_primeProduct_bound {w : ℝ} (hw : Real.exp 2 ≤ w) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPw : ∀ p ∈ P, (p : ℝ) ≤ w) (hP7 : ∀ p ∈ P, 7 ≤ p) :
    primeProduct P (1 - 1 / Real.log w) ≤ (1 + Real.log w) ^ 18 := by
  have hlw := log_cutoff_ge_two hw
  have hlwpos : 0 < Real.log w := by linarith
  have hα : 1 / Real.log w ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlw
  have hσ : 0 < 1 - 1 / Real.log w := by linarith
  have hL : 0 < 1 + Real.log w := by linarith
  have hlogL : 0 ≤ Real.log (1 + Real.log w) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (primeProduct P (1 - 1 / Real.log w)) ≤
      (2 * Real.exp 1) * ∑ p ∈ P, 1 / (p : ℝ) := by
    rw [log_primeProduct P hP hσ, mul_sum]
    apply sum_le_sum
    intro p hp
    simpa [div_eq_mul_inv, mul_assoc] using large_prime_logFactor_le hlwpos (hP p hp) (hPw p hp) (hP7 p hp)
  have hrecip := prime_reciprocal_sum_le hlwpos P hP hPw
  have he2 : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hlog2 : Real.log (primeProduct P (1 - 1 / Real.log w)) ≤ 18 * Real.log (1 + Real.log w) := by
    apply hlog1.trans
    apply (mul_le_mul_of_nonneg_left hrecip (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)).trans
    nlinarith only [mul_le_mul_of_nonneg_right he2 hlogL]
  apply (Real.log_le_log_iff (primeProduct_pos P hσ) (pow_pos hL 18)).mp
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  exact hlog2

/-- The three primes below seven cost at most `4^3`; all others use reciprocal-prime control. -/
theorem small_primeProduct_bound {w : ℝ} (hw : Real.exp 2 ≤ w) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPw : ∀ p ∈ P, (p : ℝ) ≤ w) :
    primeProduct P (1 - 1 / Real.log w) ≤ 64 * (1 + Real.log w) ^ 18 := by
  let A : Finset ℕ := P.filter (fun p ↦ p < 7)
  let B : Finset ℕ := P.filter (fun p ↦ 7 ≤ p)
  have hlw := log_cutoff_ge_two hw
  have hα : 1 / Real.log w ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlw
  have hσ : 0 < 1 - 1 / Real.log w := by linarith
  have hA : ∀ p ∈ A, p.Prime := fun p hp ↦ hP p (mem_filter.mp hp).1
  have hB : ∀ p ∈ B, p.Prime := fun p hp ↦ hP p (mem_filter.mp hp).1
  have hAsub : A ⊆ {2, 3, 5} := by
    intro p hp
    have hpp := hA p hp
    have hp7 : p < 7 := (mem_filter.mp hp).2
    interval_cases p <;> (try norm_num at hpp) <;> norm_num
  have hAcard : A.card ≤ 3 := by simpa using card_le_card hAsub
  have hAprod : primeProduct A (1 - 1 / Real.log w) ≤ 64 := by
    rw [primeProduct, filter_true_of_mem hA]
    calc _ ≤ ∏ _p ∈ A, (4 : ℝ) := prod_le_prod₀
             (fun p hp ↦ (primeFactor_pos hσ (hA p hp)).le)
             (fun p hp ↦ primeFactor_le_four (by linarith) (hA p hp))
         _ = (4 : ℝ) ^ A.card := by simp
         _ ≤ 64 := by
           have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hAcard
           norm_num at h
           exact h
  have hBprod : primeProduct B (1 - 1 / Real.log w) ≤ (1 + Real.log w) ^ 18 :=
    large_primeProduct_bound hw B hB
      (fun p hp ↦ hPw p (mem_filter.mp hp).1) (fun p hp ↦ (mem_filter.mp hp).2)
  have hUnion : A ∪ B = P := by
    ext p
    by_cases hp : p ∈ P
    · by_cases hp7 : p < 7
      · simp [A, B, hp, hp7]
      · have hpge : 7 ≤ p := Nat.le_of_not_gt hp7
        simp [A, B, hp, hp7, hpge]
    · simp [A, B, hp]
  calc _ = primeProduct (A ∪ B) (1 - 1 / Real.log w) := by rw [hUnion]
       _ ≤ primeProduct A (1 - 1 / Real.log w) * primeProduct B (1 - 1 / Real.log w) :=
         primeProduct_union_le _ _ hσ
       _ ≤ 64 * (1 + Real.log w) ^ 18 :=
         mul_le_mul hAprod hBprod (primeProduct_pos B hσ).le (by norm_num)

end Erdos287.RoughMoebius
