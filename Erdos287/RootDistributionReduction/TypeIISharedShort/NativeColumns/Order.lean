import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeColumns.Point

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIIShared_hb_short_arity_le {k : ℕ} (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ)) :
    k ≤ 7 := by
  have hc : k + 1 ≤ (HeathBrown.factors U j).length := by
    calc
      k + 1 = Fintype.card ↥(selectionᶜ) := by
        simpa only [Fintype.card_fin] using Fintype.card_congr e
      _ ≤ Fintype.card (Fin (HeathBrown.factors U j).length) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = _ := Fintype.card_fin _
  rw [HeathBrown.factors_length U hj] at hc
  omega

theorem typeIIShared_hb_short_point_of_order_M26 {k : ℕ} (U j a : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (n : ℕ) (hn : 0 < n) (hnN : (n : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖hbRawShortColumn U j a box selection n‖ ≤ N ^ DITail.omega :=
  typeIIShared_hb_short_point_M26 (typeIIShared_hb_short_arity_le U j hj hj4 selection e)
    U j a box selection e hmax hN hVupper hprod n hn hnN

end
end Erdos287.PairPrimeMoment
