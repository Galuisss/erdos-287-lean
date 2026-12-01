import Erdos287.RoughFactors.Character

/-! Explicit rough constant-character sums from periodicity and a Rankin tail. -/

noncomputable section

open ArithmeticFunction Complex Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughFactors

open Erdos287.RoughMoebius

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma norm_excludedTwist_le_one (P : Finset ℕ) (d : ℕ) : ‖excludedTwist χ P d‖ ≤ 1 := by
  have hχ := χ.norm_le_one (d : ZMod q)
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by norm_cast; exact ArithmeticFunction.abs_moebius_le_one
  have hH : ‖(smoothIndicator P d : ℂ)‖ ≤ 1 := by
    rw [smoothIndicator_eq]
    split_ifs <;> norm_num
  rw [excludedTwist, norm_mul, norm_mul]
  calc ‖χ (d : ZMod q)‖ * ‖(μ d : ℂ)‖ * ‖(smoothIndicator P d : ℂ)‖ ≤ 1 * 1 * 1 := by gcongr
       _ = 1 := by norm_num

lemma one_small_term_bound (P : Finset ℕ) (hχ : χ ≠ 1) {T : ℝ} {d : ℕ}
    (hd : 0 < d) (hds : (d : ℝ) ≤ Real.sqrt T) :
    ‖excludedTwist χ P d * characterSum χ (T / d)‖ ≤
      ((q : ℝ) * Real.sqrt T) * smoothWeight P 1 d := by
  by_cases hm : d ∈ Nat.factoredNumbers P
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [smoothWeight, ite_eq_left hm]
    have hnorm : ‖excludedTwist χ P d * characterSum χ (T / d)‖ ≤ q := by
      rw [norm_mul]
      exact (mul_le_mul (norm_excludedTwist_le_one χ P d)
        (norm_characterSum_le_modulus χ hχ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    apply hnorm.trans
    have hratio : 1 ≤ Real.sqrt T / d := (one_le_div hdpos).mpr hds
    calc (q : ℝ) = q * 1 := by ring
         _ ≤ q * (Real.sqrt T / d) := mul_le_mul_of_nonneg_left hratio q.cast_nonneg
         _ = _ := by rw [Real.rpow_neg_one]; ring
  · simp [excludedTwist, smoothIndicator_eq, smoothWeight, hm]

lemma one_large_term_bound (P : Finset ℕ) {T α : ℝ} {d : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hd : 0 < d) (hds : Real.sqrt T ≤ (d : ℝ)) :
    ‖excludedTwist χ P d * characterSum χ (T / d)‖ ≤
      T ^ (1 - α / 2) * smoothWeight P (1 - α) d := by
  by_cases hm : d ∈ Nat.factoredNumbers P
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [smoothWeight, ite_eq_left hm]
    have hnorm : ‖excludedTwist χ P d * characterSum χ (T / d)‖ ≤ T / d := by
      rw [norm_mul]
      have hC : ‖characterSum χ (T / d)‖ ≤ T / d :=
        (norm_characterSum_le χ _).trans (Nat.floor_le (div_pos hT hdpos).le)
      exact (mul_le_mul (norm_excludedTwist_le_one χ P d) hC (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact hnorm.trans (quotient_rankin_power hT hdpos hds hα)
  · simp [excludedTwist, smoothIndicator_eq, smoothWeight, hm]

lemma roughOneSum_bound_products (P : Finset ℕ) (hχ : χ ≠ 1) {T α : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hα1 : α < 1) :
    ‖roughOneSum χ P T‖ ≤ ((q : ℝ) * Real.sqrt T) * primeProduct P 1 +
      T ^ (1 - α / 2) * primeProduct P (1 - α) := by
  rw [roughOneSum_eq_convolution]
  apply (norm_sum_le _ _).trans
  have hpoint : ∀ d ∈ Icc 1 ⌊T⌋₊,
      ‖excludedTwist χ P d * characterSum χ (T / d)‖ ≤
        ((q : ℝ) * Real.sqrt T) * smoothWeight P 1 d +
        T ^ (1 - α / 2) * smoothWeight P (1 - α) d := by
    intro d hd
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    by_cases hds : (d : ℝ) ≤ Real.sqrt T
    · exact (one_small_term_bound χ P hχ hdpos hds).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hT.le _) (smoothWeight_nonneg P _ d)))
    · exact (one_large_term_bound χ P hT hα hdpos (le_of_lt (lt_of_not_ge hds))).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (smoothWeight_nonneg P _ d)))
  apply (sum_le_sum hpoint).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finite_smoothWeight_le P (by norm_num : (0 : ℝ) < 1) _) (by positivity))
    (mul_le_mul_of_nonneg_left (finite_smoothWeight_le P (by linarith : 0 < 1 - α) _) (Real.rpow_nonneg hT.le _))

def loss (w : ℝ) (r : ℕ) : ℝ :=
  1000000 * (r.divisors.card : ℝ) ^ 2 * (2 + Real.log w) ^ 20

lemma loss_nonneg (w : ℝ) (r : ℕ) : 0 ≤ loss w r := by unfold loss; positivity

lemma roughOneSum_raw_bound (hχ : χ ≠ 1) {T w : ℝ} {r : ℕ}
    (hT : 0 < T) (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖roughOneSum χ (forbiddenPrimes w r) T‖ ≤
      loss w r * ((q : ℝ) * Real.sqrt T + T ^ (1 - 1 / (2 * Real.log w))) := by
  have hr0 : r ≠ 0 := by omega
  have hlw := log_cutoff_ge_two hw
  have hα : 0 < 1 / Real.log w := by positivity
  have hα1 : 1 / Real.log w < 1 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlw
    linarith
  have hs := roughOneSum_bound_products χ (forbiddenPrimes w r) hχ hT hα hα1
  have hp0 := forbidden_primeProduct_bound hw hr0 (σ := 1) (by linarith : 1 - 1 / Real.log w ≤ 1)
  have hp1 := forbidden_primeProduct_bound hw hr0 (σ := 1 - 1 / Real.log w) le_rfl
  have hb := add_le_add
    (mul_le_mul_of_nonneg_left hp0 (show 0 ≤ (q : ℝ) * Real.sqrt T by positivity))
    (mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg hT.le (1 - (1 / Real.log w) / 2)))
  apply hs.trans
  have hExp : 1 - (1 / Real.log w) / 2 = 1 - 1 / (2 * Real.log w) := by ring
  rw [hExp] at hb ⊢
  exact hb.trans_eq (by unfold loss; ring)

lemma modulus_sqrt_le {T : ℝ} (hT : 1 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) :
    (q : ℝ) * Real.sqrt T ≤ 2000 * T ^ (1 - 1 / 200000 : ℝ) := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  calc _ ≤ T ^ (1 / 2000000 : ℝ) * Real.sqrt T := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
       _ = T ^ (1 / 2000000 + 1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTpos]
       _ ≤ T ^ (1 - 1 / 200000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
       _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hTpos.le _) (by norm_num)

lemma roughOneSum_bound (hχ : χ ≠ 1) {T w : ℝ} {r : ℕ}
    (hT : 1 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖roughOneSum χ (forbiddenPrimes w r) T‖ ≤
      loss w r * (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * Real.log w))) := by
  apply (roughOneSum_raw_bound χ hχ (zero_lt_one.trans_le hT) hw hr).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (modulus_sqrt_le hT hq) le_rfl) (loss_nonneg _ _)

end Erdos287.RoughFactors
