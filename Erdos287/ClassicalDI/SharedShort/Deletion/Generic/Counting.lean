import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Domain
import Mathlib.Analysis.PSeries

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem product_congruence_card (N Y s u : ℕ) [NeZero s] (a : ℤ)
    (ha : IsUnit (a : ZMod s)) :
    (((Finset.Ioc N (N + Y)).filter (fun n : ℕ => ((u * n : ℕ) : ZMod s) =
      (a : ZMod s))).card : ℝ) ≤ (Y : ℝ) / s + 1 := by
  classical
  let P := (Finset.Ioc N (N + Y)).filter
    (fun n : ℕ => ((u * n : ℕ) : ZMod s) = (a : ZMod s))
  by_cases he : P.Nonempty
  · obtain ⟨n₀, hn₀⟩ := he
    have hu := coprime_of_product_congruence u s n₀ a ha (Finset.mem_filter.mp hn₀).2
    have hunit : IsUnit (u : ZMod s) := (ZMod.isUnit_iff_coprime u s).mpr hu
    have hsub : P ⊆ (Finset.Ioc N (N + Y)).filter
        (fun n : ℕ => (n : ZMod s) = (u : ZMod s)⁻¹ * (a : ZMod s) ∧ 1 ∣ n) := by
      intro n hn
      have hp := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hp.1, ?_, one_dvd _⟩
      have hh := congrArg (fun z : ZMod s => (u : ZMod s)⁻¹ * z) hp.2
      simpa only [Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] using hh
    calc
      _ ≤ (((Finset.Ioc N (N + Y)).filter (fun n : ℕ =>
          (n : ZMod s) = (u : ZMod s)⁻¹ * (a : ZMod s) ∧ 1 ∣ n)).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Y / s : ℕ) : ℝ) + 1 := by
        have hh := ProgressionDivisors.progression_divisor_card N Y s 1
          ((u : ZMod s)⁻¹ * (a : ZMod s))
        exact_mod_cast (by simpa using hh)
      _ ≤ _ := add_le_add Nat.cast_div_le le_rfl
  · have hp : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    change (P.card : ℝ) ≤ _
    rw [hp, Finset.card_empty, Nat.cast_zero]
    positivity

theorem product_congruence_divisor_card (N Y s u p : ℕ) [NeZero s] (a : ℤ)
    (hu : u.Coprime s) (hp : p.Coprime s) :
    (((Finset.Ioc N (N + Y)).filter (fun n : ℕ =>
      ((u * n : ℕ) : ZMod s) = (a : ZMod s) ∧ p ∣ n)).card : ℝ) ≤
      (Y : ℝ) / ((s : ℝ) * p) + 1 := by
  have hunit : IsUnit (u : ZMod s) := (ZMod.isUnit_iff_coprime u s).mpr hu
  have hsub : ((Finset.Ioc N (N + Y)).filter (fun n : ℕ =>
      ((u * n : ℕ) : ZMod s) = (a : ZMod s) ∧ p ∣ n)) ⊆
      (Finset.Ioc N (N + Y)).filter (fun n : ℕ =>
        (n : ZMod s) = (u : ZMod s)⁻¹ * (a : ZMod s) ∧ p ∣ n) := by
    intro n hn
    have hh := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hh.1, ?_, hh.2.2⟩
    have he := congrArg (fun z : ZMod s => (u : ZMod s)⁻¹ * z) hh.2.1
    simpa only [Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] using he
  calc
    _ ≤ (((Finset.Ioc N (N + Y)).filter (fun n : ℕ =>
        (n : ZMod s) = (u : ZMod s)⁻¹ * (a : ZMod s) ∧ p ∣ n)).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((Y / (s * p) : ℕ) : ℝ) + 1 := by
      have hh := ProgressionDivisors.progression_divisor_card N Y s p
        ((u : ZMod s)⁻¹ * (a : ZMod s))
      exact_mod_cast (by simpa only [hp.symm.lcm_eq_mul] using hh)
    _ ≤ _ := by
      have hh := add_le_add (Nat.cast_div_le : ((Y / (s * p) : ℕ) : ℝ) ≤
        (Y : ℝ) / (s * p : ℕ)) (le_refl (1 : ℝ))
      simpa only [Nat.cast_mul] using hh

theorem Region.moduli_pos {ι : Type*} (R : Region ι) {s : ℕ} (hs : s ∈ R.moduli) : 0 < s :=
  R.sMin_pos.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1

theorem Region.moduli_card {ι : Type*} (R : Region ι) : (R.moduli.card : ℝ) ≤ 8 * R.S := by
  have hs : R.moduli ⊆ Finset.Icc 1 R.sMax := by
    intro s hs
    exact Finset.mem_Icc.mpr ⟨R.moduli_pos hs, (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2⟩
  have hh : R.moduli.card ≤ R.sMax := by
    simpa using Finset.card_le_card hs
  exact (by exact_mod_cast hh : (R.moduli.card : ℝ) ≤ R.sMax).trans R.s_upper

theorem Region.moduli_inv_sum {ι : Type*} (R : Region ι) :
    (∑ s ∈ R.moduli, (1 : ℝ) / s) ≤ 32 := by
  have hL : (0 : ℝ) < R.sMin := by exact_mod_cast R.sMin_pos
  calc
    _ ≤ ∑ _s ∈ R.moduli, (1 : ℝ) / R.sMin := by
      apply Finset.sum_le_sum
      intro s hs
      exact one_div_le_one_div_of_le hL
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1)
    _ = (R.moduli.card : ℝ) / R.sMin := by simp [div_eq_mul_inv]
    _ ≤ (8 * R.S) / R.sMin := div_le_div_of_nonneg_right R.moduli_card hL.le
    _ ≤ 32 := (div_le_iff₀ hL).mpr (by linarith [R.s_lower])

theorem Region.moduli_inv_sq_sum {ι : Type*} (R : Region ι) :
    (∑ s ∈ R.moduli, (1 : ℝ) / (s : ℝ) ^ 2) ≤ 8 / R.S := by
  have hsub : R.moduli ⊆ Finset.Ioo (R.sMin - 1) (R.sMax + 1) := by
    intro s hs
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
    exact Finset.mem_Ioo.mpr ⟨by have := R.sMin_pos; omega, by omega⟩
  have hL : (0 : ℝ) < R.sMin := by exact_mod_cast R.sMin_pos
  calc
    _ ≤ ∑ s ∈ Finset.Ioo (R.sMin - 1) (R.sMax + 1), ((s : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro s _ _
      positivity
    _ ≤ 2 / ((R.sMin - 1 : ℕ) + 1 : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (sum_Ioo_inv_sq_le (α := ℝ) (R.sMin - 1) (R.sMax + 1))
    _ = 2 / (R.sMin : ℝ) := by rw [Nat.sub_add_cancel R.sMin_pos]
    _ ≤ 8 / R.S := by
      apply (div_le_div_iff₀ hL R.S_pos).mpr
      linarith [R.s_lower]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
