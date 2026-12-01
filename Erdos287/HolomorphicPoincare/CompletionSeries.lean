import Erdos287.HolomorphicPoincare.WeightedPeriodization

/-! The actual completion envelopes form a convergent all-modulus series. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MaassPoincare

lemma completionBudget_nonneg (q : ℕ) [NeZero q] (n : ℤ) : 0 ≤ completionBudget q n := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have := Real.log_nonneg hq
  unfold completionBudget
  positivity

lemma completionBudget_div_sq_le (q n : ℕ) [NeZero q] (hn : 0 < n) :
    completionBudget q n / (q : ℝ) ^ 2 ≤
      (11 * Real.sqrt n) * ((q.divisors.card : ℝ) * (q : ℝ) ^ (-1 - (1 / 4 : ℝ))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have hl := Real.log_le_rpow_div hq.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog : 3 + 2 * Real.log q ≤ 11 * (q : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
  have hg : q.gcd n ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_right q n)
  have hgR : (q.gcd n : ℝ) ≤ n := by exact_mod_cast hg
  have hsqrt := Real.sqrt_le_sqrt hgR
  have hb : completionBudget q n ≤
      (11 * (q : ℝ) ^ (1 / 4 : ℝ)) * ((q.divisors.card : ℝ) * Real.sqrt n * Real.sqrt q) := by
    unfold completionBudget
    simp only [Int.natAbs_natCast]
    exact mul_le_mul hlog (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)) (by positivity) (by positivity)
  apply (div_le_div_of_nonneg_right hb (sq_nonneg (q : ℝ))).trans_eq
  have he : (q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt q / (q : ℝ) ^ 2 =
      (q : ℝ) ^ (-1 - (1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = (11 * Real.sqrt n) * ((q.divisors.card : ℝ) *
        ((q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt q / (q : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

theorem summable_completionBudget_div_sq {N n : ℕ} (hn : 0 < n) :
    Summable (fun q : Modulus N => completionBudget q.val n / (q.val : ℝ) ^ 2) := by
  have hs := ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left (11 * Real.sqrt n)
  exact hs.of_nonneg_of_le (fun q => div_nonneg (completionBudget_nonneg q.val n) (sq_nonneg _))
    (fun q => completionBudget_div_sq_le q.val n hn)

end

end Erdos287.HolomorphicPoincare
