module

public import Mathlib.Analysis.SumIntegralExpDecay
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! A fractional polynomial times exponential series has its exact Gamma scale. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Real

lemma fractionalExp_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => (m : ℝ) ^ (7 / 8 : ℝ) * Real.exp (-(c * m))) := by
  apply (summable_pow_mul_exp_neg_nat_mul 1 hc).of_nonneg_of_le (fun _ => by positivity)
  intro m
  by_cases hm : m = 0
  · subst m; norm_num
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa only [Real.rpow_one, pow_one] using
      Real.rpow_le_rpow_of_exponent_le hmR (by norm_num : (7 / 8 : ℝ) ≤ 1)

lemma integral_fractionalExp_le {c : ℝ} (hc : 0 < c) {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in (0 : ℝ)..M, t ^ (7 / 8 : ℝ) * Real.exp (-(c * t))) ≤
      (1 / c) ^ (15 / 8 : ℝ) * Real.Gamma (15 / 8) := by
  have he : (15 / 8 : ℝ) - 1 = 7 / 8 := by norm_num
  have hkey := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 15 / 8) hc
  rw [he] at hkey
  have hi : IntegrableOn (fun t : ℝ => t ^ (7 / 8 : ℝ) * Real.exp (-(c * t))) (Ioi 0) :=
    .of_integral_ne_zero (by
      rw [hkey]
      apply ne_of_gt
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.Gamma_pos_of_pos (by norm_num)))
  rw [intervalIntegral.integral_of_le hM, ← hkey]
  apply setIntegral_mono_set hi _ Ioc_subset_Ioi_self.eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

lemma sum_range_fractionalExp_le {c : ℝ} (hc : 0 < c) (M : ℕ) :
    (∑ m ∈ Finset.range M, (m : ℝ) ^ (7 / 8 : ℝ) * Real.exp (-(c * m))) ≤
      Real.exp c * (1 / c) ^ (15 / 8 : ℝ) * Real.Gamma (15 / 8) := by
  calc
    _ = ∑ m ∈ Finset.Ico 0 M, (m : ℝ) ^ (7 / 8 : ℝ) * Real.exp (-(c * m)) := by
      rw [Nat.Ico_zero_eq_range]
    _ ≤ ∫ t in (0 : ℝ)..M, t ^ (7 / 8 : ℝ) * Real.exp (-(c * (t - 1))) := by
      simpa only [Nat.cast_zero] using (sum_mul_Ico_le_integral_of_monotone_antitone
        (f := fun t : ℝ => t ^ (7 / 8 : ℝ))
        (g := fun t : ℝ => Real.exp (-(c * t))) (Nat.zero_le M)
        (by
          intro x hx y hy hxy
          exact Real.rpow_le_rpow (by simpa using hx.1) hxy (by norm_num))
        (by
          intro x hx y hy hxy
          exact Real.exp_le_exp.mpr (by nlinarith))
        (by norm_num) (by positivity))
    _ = Real.exp c * ∫ t in (0 : ℝ)..M, t ^ (7 / 8 : ℝ) * Real.exp (-(c * t)) := by
      simp_rw [mul_sub, mul_one, neg_sub, sub_eq_add_neg, Real.exp_add]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (integral_fractionalExp_le hc (Nat.cast_nonneg M))
        (Real.exp_pos c).le
      simpa only [mul_assoc] using hh

theorem tsum_fractionalExp_le {c : ℝ} (hc : 0 < c) :
    (∑' m : ℕ, (m : ℝ) ^ (7 / 8 : ℝ) * Real.exp (-(c * m))) ≤
      Real.exp c * (1 / c) ^ (15 / 8 : ℝ) * Real.Gamma (15 / 8) := by
  exact (fractionalExp_summable hc).tsum_le_of_sum_range_le (sum_range_fractionalExp_le hc)

end

end Erdos287.HolomorphicPoincare
