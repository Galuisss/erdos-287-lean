import Erdos287.RootDistributionReduction.ModerateTypeI.JointLogBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped ContDiff

theorem iteratedDeriv_iteratedDeriv_add (a b : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem mixed_log_product_expansion (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b : ℕ) (p q : ℝ) :
    iteratedDeriv a (fun x ↦ iteratedDeriv b (fun y ↦ f x * g (x + y)) q) p =
      ∑ k ∈ range (a + 1), (a.choose k : ℝ) * iteratedDeriv k f p * iteratedDeriv (a - k + b) g (p + q) := by
  have he : (fun x ↦ iteratedDeriv b (fun y ↦ f x * g (x + y)) q) =
      fun x ↦ f x * iteratedDeriv b g (x + q) := by
    funext x
    have hs : ContDiff ℝ b (fun y ↦ g (x + y)) := (hg.comp (contDiff_const.add contDiff_id)).of_le (by simp)
    rw [iteratedDeriv_const_mul (f := fun y ↦ g (x + y)) (f x) hs.contDiffAt,
      iteratedDeriv_comp_const_add]
  rw [he]
  have hgb : ContDiff ℝ ∞ (iteratedDeriv b g) := by
    rw [iteratedDeriv_eq_iterate]
    exact hg.iterate_deriv b
  have hs : ContDiff ℝ a (fun x ↦ iteratedDeriv b g (x + q)) :=
    (hgb.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  change iteratedDeriv a (f * (fun x ↦ iteratedDeriv b g (x + q))) p = _
  rw [iteratedDeriv_mul (f := f) (g := fun x ↦ iteratedDeriv b g (x + q))
    (hf.contDiffAt.of_le (by simp)) hs.contDiffAt]
  apply sum_congr rfl
  intro k hk
  rw [iteratedDeriv_comp_add_const, iteratedDeriv_iteratedDeriv_add]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem mixed_log_unit_cutoff_bound_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 0 < M) (hY : 0 < Y)
    (L R X Z : ℝ) (hR : R ≤ 2 * M) (hZ : Z ≤ 2 * Y)
    (a b : ℕ) (hab : a + b ≤ 30) (p q : ℝ) :
    |iteratedDeriv a (fun x ↦ iteratedDeriv b (fun y ↦
      typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp x) *
        typeILongCutoff DICutoff.order (typeILongWidth N Y) X Z (Real.exp (x + y))) q) p| ≤
      N ^ (((a + b : ℕ) : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let f := fun x ↦ typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp x)
  let g := fun x ↦ typeILongCutoff DICutoff.order (typeILongWidth N Y) X Z (Real.exp x)
  have hf : ContDiff ℝ ∞ f := (typeILongCutoff_contDiff _ _ _ _).comp Real.contDiff_exp
  have hg : ContDiff ℝ ∞ g := (typeILongCutoff_contDiff _ _ _ _).comp Real.contDiff_exp
  have htwo : (2 : ℝ) ^ a ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show a ≤ 30 by omega))
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [log_scale_lower_M26 hN]
  change |iteratedDeriv a (fun x ↦ iteratedDeriv b (fun y ↦ f x * g (x + y)) q) p| ≤ _
  rw [mixed_log_product_expansion f g hf hg]
  calc
    _ ≤ ∑ k ∈ range (a + 1), |(a.choose k : ℝ) * iteratedDeriv k f p * iteratedDeriv (a - k + b) g (p + q)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (a + 1), (a.choose k : ℝ) *
        N ^ (((a + b : ℕ) : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro k hk
      have hka : k ≤ a := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hf' := typeILongCutoff_log_derivative_M26 hN M hM k (by omega) L R p hR
      have hg' := typeILongCutoff_log_derivative_M26 hN Y hY (a - k + b) (by omega) X Z (p + q) hZ
      calc
        _ ≤ (a.choose k : ℝ) * N ^ ((k : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) *
            N ^ (((a - k + b : ℕ) : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _)) hg' (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hN0]
          congr 2
          rw [Nat.cast_add, Nat.cast_sub hka, Nat.cast_add]
          ring
    _ = (2 : ℝ) ^ a * N ^ (((a + b : ℕ) : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      rw [← sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose a
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (((a + b : ℕ) : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
