module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_product_strip_card (U : Finset ℕ) {v : ℕ} (hv : 0 < v)
    (L R K : ℕ) (hR : R ≤ L + K) :
    ((U.filter fun u => L < u * v ∧ u * v ≤ R)).card ≤ K / v + 1 := by
  classical
  have hs : U.filter (fun u => L < u * v ∧ u * v ≤ R) ⊆ Ioc (L / v) (R / v) := by
    intro u hu
    obtain ⟨hu, hL, hRu⟩ := mem_filter.mp hu
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hv).mpr hL,
      (Nat.le_div_iff_mul_le hv).mpr hRu⟩
  have hadd : (L + K) / v ≤ L / v + K / v + 1 := by
    rw [Nat.add_div hv]
    split_ifs <;> omega
  have hdiv : R / v ≤ (L + K) / v := Nat.div_le_div_right hR
  calc
    _ ≤ (Ioc (L / v) (R / v)).card := card_le_card hs
    _ = R / v - L / v := Nat.card_Ioc _ _
    _ ≤ _ := by
      apply Nat.sub_le_of_le_add
      omega

theorem typeIIShared_two_product_strips_card (U : Finset ℕ) {v : ℕ} (hv : 0 < v)
    (L R K : ℕ) :
    ((U.filter fun u => L < u * v ∧ u * v ≤ L + K) ∪
      (U.filter fun u => R - K < u * v ∧ u * v ≤ R)).card ≤ 2 * (K / v + 1) := by
  have h₁ := typeIIShared_product_strip_card U hv L (L + K) K le_rfl
  have h₂ := typeIIShared_product_strip_card U hv (R - K) R K (by omega)
  exact (card_union_le _ _).trans (by omega)

end Erdos287.PairPrimeMoment
