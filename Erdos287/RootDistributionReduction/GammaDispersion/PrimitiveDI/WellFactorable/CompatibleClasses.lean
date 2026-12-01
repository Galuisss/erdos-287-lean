import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortCompatibleClasses (base D n₁ : ℕ) : Finset ℕ :=
  (range (base * D)).filter (fun u : ℕ ↦ u ≡ n₁ [MOD base])

theorem sharedShortCompatibleClasses_card_le (base D n₁ : ℕ) (hbase : 0 < base) :
    (sharedShortCompatibleClasses base D n₁).card ≤ D := by
  rw [← card_range D]
  apply card_le_card_of_injOn (fun u : ℕ ↦ u / base)
  · intro u hu
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hbase).mpr
    simpa only [card_range, Nat.mul_comm D] using mem_range.mp (mem_filter.mp hu).1
  · intro u hu v hv he
    change u / base = v / base at he
    have hmod : u % base = v % base :=
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    calc
      u = u % base + base * (u / base) := (Nat.mod_add_div _ _).symm
      _ = v % base + base * (v / base) := by rw [hmod, he]
      _ = v := Nat.mod_add_div _ _

theorem sharedShortCompatiblePairs_card_le (base D n₁ : ℕ) (hbase : 0 < base) :
    (sharedShortCompatibleClasses base D n₁ ×ˢ range D).card ≤ D ^ 2 := by
  rw [card_product, card_range, pow_two]
  exact Nat.mul_le_mul_right D (sharedShortCompatibleClasses_card_le base D n₁ hbase)

end

end Erdos287.PairPrimeMoment
