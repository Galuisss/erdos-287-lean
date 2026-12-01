import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Native
import Mathlib.Data.Nat.Factorization.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirst_sum_gcd_le (n U : ℕ) (hn : 0 < n) :
    (∑ r ∈ Ioc 0 U, n.gcd r) ≤ U * n.divisors.card := by
  classical
  calc
    _ ≤ ∑ r ∈ Ioc 0 U, ∑ d ∈ n.divisors, if d ∣ r then d else 0 := by
      apply sum_le_sum
      intro r hr
      have hh := single_le_sum (f := fun d : ℕ ↦ if d ∣ r then d else 0)
        (fun d hd ↦ Nat.zero_le _) (Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_left n r, hn.ne'⟩)
      simpa only [Nat.gcd_dvd_right, ite_true] using hh
    _ = ∑ d ∈ n.divisors, d * (U / d) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simp [Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ ≤ ∑ _d ∈ n.divisors, U := sum_le_sum fun d hd ↦ Nat.mul_div_le U d
    _ = _ := by simp [mul_comm]

theorem typeIFirst_sum_gcd_quotient_le (R : Finset ℕ) (U : ℕ) (L C : ℝ)
    (hL : 0 < L) (hR : ∀ r ∈ R, 0 < r ∧ L ≤ r ∧ r ≤ U)
    (hC : ∀ r ∈ R, (r.divisors.card : ℝ) ≤ C) :
    (∑ r₁ ∈ R, ∑ r₂ ∈ R, (r₁.gcd r₂ : ℝ) / r₁) ≤
      (R.card : ℝ) * U * C / L := by
  classical
  have hsub : R ⊆ Ioc 0 U := by
    intro r hr
    exact mem_Ioc.mpr ⟨(hR r hr).1, (hR r hr).2.2⟩
  calc
    _ ≤ ∑ r₁ ∈ R, ((U : ℝ) * r₁.divisors.card) / r₁ := by
      apply sum_le_sum
      intro r hr
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)).trans
      exact_mod_cast typeIFirst_sum_gcd_le r U (hR r hr).1
    _ ≤ ∑ _r ∈ R, (U : ℝ) * C / L := by
      apply sum_le_sum
      intro r hr
      have hrR : (0 : ℝ) < r := by exact_mod_cast (hR r hr).1
      exact (div_le_div_of_nonneg_left (by positivity) hL (hR r hr).2.1).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC r hr) (Nat.cast_nonneg _)) hL.le)
    _ = _ := by simp; ring

end

end Erdos287.PairPrimeMoment
