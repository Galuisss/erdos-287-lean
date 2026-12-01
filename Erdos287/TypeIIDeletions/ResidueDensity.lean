module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.TypeIIDeletions

open Finset

theorem residue_class_card_lower {q U : ℕ} [NeZero q] (a : ZMod q) :
    U / q ≤ (((Icc 1 U).filter fun u : ℕ => (u : ZMod q) = a)).card := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let r := if a.val = 0 then q else a.val
  have hr0 : 0 < r := by
    dsimp [r]
    split_ifs <;> omega
  have hrq : r ≤ q := by
    dsimp [r]
    split_ifs
    · exact le_rfl
    · exact (ZMod.val_lt a).le
  have hra : (r : ZMod q) = a := by
    by_cases hv : a.val = 0
    · have ha : a = 0 := by simpa only [hv, Nat.cast_zero] using (ZMod.natCast_zmod_val a).symm
      simp [r, hv, ha]
    · simpa only [r, hv, ite_false] using ZMod.natCast_zmod_val a
  have hdiv := Nat.mod_add_div U q
  have hprod : q * (U / q) ≤ U := by omega
  calc
    _ = (range (U / q)).card := by simp
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun j : ℕ => q * j + r)
      · intro j hj
        have hjq : j + 1 ≤ U / q := by have := mem_range.mp hj; omega
        have hupper := (Nat.mul_le_mul_left q hjq).trans hprod
        refine mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hr0.trans_le (Nat.le_add_left r (q * j)), by nlinarith only [hupper, hrq]⟩, ?_⟩
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hra]
      · intro j hj k hk he
        nlinarith only [he, hq]

theorem residue_density_le_card {q U : ℕ} [NeZero q] (a : ZMod q) (hU : q ≤ U) :
    (1 : ℝ) / q ≤ (2 / (U : ℝ)) *
      (((Icc 1 U).filter fun u : ℕ => (u : ZMod q) = a).card : ℝ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hu0 : 0 < U := hq.trans_le hU
  have hdpos : 0 < U / q := Nat.div_pos hU hq
  have hmul : q ≤ q * (U / q) := by nlinarith only [hdpos, hq]
  have hmod := Nat.mod_lt U hq
  have hdiv := Nat.mod_add_div U q
  have hc := residue_class_card_lower (U := U) a
  have hnum : U ≤ 2 * q * (((Icc 1 U).filter fun u : ℕ => (u : ZMod q) = a)).card := by
    have hh := Nat.mul_le_mul_left (2 * q) hc
    nlinarith only [hmod, hdiv, hmul, hh]
  have hnumR : (U : ℝ) ≤ 2 * (q : ℝ) *
      (((Icc 1 U).filter fun u : ℕ => (u : ZMod q) = a).card : ℝ) := by exact_mod_cast hnum
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have huR : (0 : ℝ) < U := by exact_mod_cast hu0
  rw [div_mul_eq_mul_div]
  exact (div_le_div_iff₀ hqR huR).mpr (by nlinarith only [hnumR])

end Erdos287.TypeIIDeletions
