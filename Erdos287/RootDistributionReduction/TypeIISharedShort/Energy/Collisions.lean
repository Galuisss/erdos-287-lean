import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Carriers

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIISharedCollisions_card_le_lines (H : Finset ℕ) (J n n' : ℕ) :
    (typeIISharedCollisions H J n n').card ≤
      ∑ p ∈ typeIISharedPairs H J,
        (typeIFirstLineFibre H n n' (typeIISharedDeterminant n n' p)).card := by
  rw [card_eq_sum_card_fiberwise (s := typeIISharedCollisions H J n n')
    (t := typeIISharedPairs H J) (f := Prod.fst)
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_le_sum
  intro p hp
  apply card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2)
  · intro q hq
    have hq' := mem_filter.mp hq
    have hq'' := mem_filter.mp hq'.1
    have hsecond := mem_filter.mp (mem_product.mp hq''.1).2
    refine mem_filter.mpr ⟨hsecond.1, ?_⟩
    change typeIISharedDeterminant n n' q.2 = typeIISharedDeterminant n n' p
    exact hq''.2.symm.trans (congrArg (typeIISharedDeterminant n n') hq'.2)
  · intro q hq r hr he
    exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) he

theorem typeIISharedCollisions_card_le_real (H : Finset ℕ) (J L Y n n' : ℕ)
    (hH : H ⊆ Ioc L (L + Y)) (hn : 0 < n) :
    ((typeIISharedCollisions H J n n').card : ℝ) ≤
      ((typeIISharedPairs H J).card : ℝ) * (1 + (Y : ℝ) * n.gcd n' / n) := by
  have hc : ((typeIISharedCollisions H J n n').card : ℝ) ≤
      ∑ p ∈ typeIISharedPairs H J,
        ((typeIFirstLineFibre H n n' (typeIISharedDeterminant n n' p)).card : ℝ) := by
    exact_mod_cast typeIISharedCollisions_card_le_lines H J n n'
  apply hc.trans
  calc
    _ ≤ ∑ _p ∈ typeIISharedPairs H J, (1 + (Y : ℝ) * n.gcd n' / n) := by
      apply sum_le_sum
      intro p hp
      exact typeIFirstLineFibre_card_le_real H L Y n n' hH hn _
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

theorem typeIISharedPairs_Icc_card (H : Finset ℕ) (J Y : ℕ) [NeZero J]
    (hH : H ⊆ Icc 1 Y) :
    ((typeIISharedPairs H J).card : ℝ) ≤ (Y : ℝ) ^ 2 / J + Y := by
  have hH' : H ⊆ Ioc 0 (0 + Y) := by intro h hh; have hi := mem_Icc.mp (hH hh); exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hcard : H.card ≤ Y := (card_le_card hH).trans_eq (by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ (H.card : ℝ) * ((Y : ℝ) / J + 1) := typeIISharedPairs_card_le_real H J 0 Y hH'
    _ ≤ (Y : ℝ) * ((Y : ℝ) / J + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

theorem typeIISharedCollisions_Icc_card (H : Finset ℕ) (J Y n n' : ℕ) [NeZero J]
    (hH : H ⊆ Icc 1 Y) (hn : 0 < n) :
    ((typeIISharedCollisions H J n n').card : ℝ) ≤
      ((Y : ℝ) ^ 2 / J + Y) * (1 + (Y : ℝ) * n.gcd n' / n) := by
  have hH' : H ⊆ Ioc 0 (0 + Y) := by intro h hh; have hi := mem_Icc.mp (hH hh); exact mem_Ioc.mpr ⟨by omega, by omega⟩
  exact (typeIISharedCollisions_card_le_real H J 0 Y n n' hH' hn).trans
    (mul_le_mul_of_nonneg_right (typeIISharedPairs_Icc_card H J Y hH) (by positivity))

end
end Erdos287.PairPrimeMoment
