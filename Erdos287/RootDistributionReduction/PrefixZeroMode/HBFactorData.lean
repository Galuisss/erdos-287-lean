import Erdos287.RootDistributionReduction.HBFactorBoxes
import Erdos287.RootDistributionReduction.PrefixZeroMode.RoughRestriction
import Erdos287.RatioAverage.RoughBox

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem rough_dyadic_factor_values (f : ArithmeticFunction ℝ) (kind : RoughFactors.Kind)
    (b cap : ℕ)
    (hf : ∀ m ∈ Ico (2 ^ b) (2 ^ (b + 1)),
      (f m : ℂ) = if m ≤ cap then RoughFactors.factor kind m else 0) (w : ℝ) (n : ℕ) :
    (roughArithmetic w (dyadicArithmeticFactor f b) n : ℂ) =
      if n ∈ Icc (2 ^ b) (min cap (2 ^ (b + 1) - 1)) then roughFactor kind w n else 0 := by
  have hp : 0 < (2 : ℕ) ^ (b + 1) := Nat.two_pow_pos _
  by_cases hn : n ∈ Ico (2 ^ b) (2 ^ (b + 1))
  · have hmem : n ∈ Icc (2 ^ b) (min cap (2 ^ (b + 1) - 1)) ↔ n ≤ cap := by
      have hh := mem_Ico.mp hn
      simp only [mem_Icc, le_min_iff]
      omega
    change ((if RoughMoebius.isRough w 1 n then
      (if n ∈ Ico (2 ^ b) (2 ^ (b + 1)) then f n else 0) else 0 : ℝ) : ℂ) = _
    rw [ite_eq_left hn]
    by_cases hr : RoughMoebius.isRough w 1 n
    · rw [ite_eq_left hr, hf n hn]
      simp only [roughFactor, ite_eq_left hr, hmem]
    · simp only [ite_eq_right hr, Complex.ofReal_zero, roughFactor]
      simp [hr]
  · have hnot : n ∉ Icc (2 ^ b) (min cap (2 ^ (b + 1) - 1)) := by
      intro hh
      have ht := mem_Icc.mp hh
      have hu := (le_min_iff.mp ht.2).2
      exact hn (mem_Ico.mpr ⟨ht.1, by omega⟩)
    change ((if RoughMoebius.isRough w 1 n then
      (if n ∈ Ico (2 ^ b) (2 ^ (b + 1)) then f n else 0) else 0 : ℝ) : ℂ) = _
    simp [hn, hnot]

/-- Every original HB factor retains its actual truncation and its true rough value. -/
theorem hb_rough_factor_data (U j b : ℕ) {f : ArithmeticFunction ℝ}
    (hf : f ∈ HeathBrown.factors U j) :
    ∃ kind : RoughFactors.Kind, ∃ cap : ℕ, cap ≤ 2 ^ (b + 1) - 1 ∧
      ∀ w n, (roughArithmetic w (dyadicArithmeticFactor f b) n : ℂ) =
        if n ∈ Icc (2 ^ b) cap then roughFactor kind w n else 0 := by
  simp only [HeathBrown.factors, List.mem_append, List.mem_singleton] at hf
  rcases hf with (hμ | hζ) | hlog
  · rw [List.eq_of_mem_replicate hμ]
    refine ⟨.moebius, min U (2 ^ (b + 1) - 1), min_le_right _ _, ?_⟩
    apply rough_dyadic_factor_values
    intro m hm
    rw [HeathBrown.moebiusTrunc_apply]
    split_ifs
    · simp only [RoughFactors.factor]
      norm_cast
    · rfl
  · rw [List.eq_of_mem_replicate hζ]
    refine ⟨.one, 2 ^ (b + 1) - 1, le_rfl, ?_⟩
    have hh := rough_dyadic_factor_values (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      .one b (2 ^ (b + 1) - 1) ?_
    · simpa only [min_self] using hh
    · intro m hm
      have hm0 : m ≠ 0 := (Nat.two_pow_pos b).trans_le (mem_Ico.mp hm).1 |>.ne'
      have hmcap : m ≤ 2 ^ (b + 1) - 1 := by have := (mem_Ico.mp hm).2; omega
      simp [ArithmeticFunction.zeta_apply, hm0, hmcap, RoughFactors.factor]
  · rw [hlog]
    refine ⟨.log, 2 ^ (b + 1) - 1, le_rfl, ?_⟩
    have hh := rough_dyadic_factor_values ArithmeticFunction.log .log b (2 ^ (b + 1) - 1) ?_
    · simpa only [min_self] using hh
    · intro m hm
      have hmcap : m ≤ 2 ^ (b + 1) - 1 := by have := (mem_Ico.mp hm).2; omega
      simp [ArithmeticFunction.log_apply, hmcap, RoughFactors.factor]

end

end Erdos287.PairPrimeMoment
