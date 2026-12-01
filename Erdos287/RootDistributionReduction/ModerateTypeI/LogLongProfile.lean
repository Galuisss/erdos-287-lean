import Erdos287.RootDistributionReduction.ModerateTypeI.MixedLog

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped ContDiff Topology

theorem abs_iteratedDeriv_id_le (j : ℕ) (p : ℝ) : |iteratedDeriv j (fun x : ℝ ↦ x) p| ≤ 1 + |p| := by
  rw [iteratedDeriv_fun_id]
  split_ifs <;> norm_num only [abs_one, abs_zero] <;> linarith only [abs_nonneg p]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILogLongProfile_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M : ℕ) (hM : 0 < M)
    (L R : ℕ) (hL : 0 < L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (j : ℕ) (hj : j ≤ 30) (p : ℝ) :
    |iteratedDeriv j (fun x ↦ x * typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp x)) p| ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hw := typeILongWidth_pos hN0 hM
  let g := fun x ↦ typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp x)
  have hg : ContDiff ℝ ∞ g := (typeILongCutoff_contDiff _ _ _ _).comp Real.contDiff_exp
  by_cases hp : (L : ℝ) ≤ Real.exp p ∧ Real.exp p ≤ R
  · have hpc : 0 ≤ p := Real.one_le_exp_iff.mp
      ((show (1 : ℝ) ≤ L by exact_mod_cast hL).trans hp.1)
    have hpN := Real.log_le_log (Real.exp_pos p) (hp.2.trans hRN)
    rw [Real.log_exp, Real.log_pow] at hpN
    norm_num only [Nat.cast_ofNat] at hpN
    have hlog : 1 + |p| ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
      rw [abs_of_nonneg hpc]
      apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
      simp only [pow_one]
      linarith only [hpN, one_le_log_of_M26_quarter_le hN]
    have htwo : (2 : ℝ) ^ j ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
      apply le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
      apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
      simp only [pow_one]
      linarith only [log_scale_lower_M26 hN]
    change |iteratedDeriv j (id * g) p| ≤ _
    rw [iteratedDeriv_mul ((contDiff_id : ContDiff ℝ j (id : ℝ → ℝ)).contDiffAt) (hg.contDiffAt.of_le (by simp))]
    calc
      _ ≤ ∑ k ∈ range (j + 1), |(j.choose k : ℝ) * iteratedDeriv k id p * iteratedDeriv (j - k) g p| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (j + 1), (j.choose k : ℝ) * (1 + |p|) *
          N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
        apply sum_le_sum
        intro k hk
        have hkj : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_iteratedDeriv_id_le k p) (Nat.cast_nonneg _)) _ (abs_nonneg _) (by positivity)
        apply (typeILongCutoff_log_derivative_M26 hN M hM (j - k) (by omega) L R p hRM).trans
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have hh : ((j - k : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j k
        have hη : 0 ≤ typeISmoothingExponent := by norm_num [typeISmoothingExponent]
        nlinarith only [hh, hη]
      _ = (2 : ℝ) ^ j * (1 + |p|) * N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
        rw [← sum_mul, ← sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) *
          N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  · have he : (fun x ↦ x * g x) =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)) := by
      rcases not_and_or.mp hp with hlo | hhi
      · have hlp : Real.exp p < L := lt_of_not_ge hlo
        filter_upwards [Real.continuous_exp.continuousAt.eventually (eventually_lt_nhds hlp)] with x hx
        rw [show g x = 0 from typeILongCutoff_zero_left _ hw hx.le, mul_zero]
      · have hrp : (R : ℝ) < Real.exp p := lt_of_not_ge hhi
        filter_upwards [Real.continuous_exp.continuousAt.eventually (eventually_gt_nhds hrp)] with x hx
        rw [show g x = 0 from typeILongCutoff_zero_right _ hw hx.le, mul_zero]
    change |iteratedDeriv j (fun x ↦ x * g x) p| ≤ _
    rw [he.iteratedDeriv_eq j, iteratedDeriv_fun_const_zero, abs_zero]
    positivity

end

end Erdos287.PairPrimeMoment
