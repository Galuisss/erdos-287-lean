import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeColumns.Order
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntervalClassSource
import Erdos287.RootDistributionReduction.PrefixZeroMode.ProductMellinFrequency

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {k : ℕ} (U j a : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
  (box : Fin (HeathBrown.factors U j).length → ℕ)
  (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
  (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
  (hVupper : V ≤ Real.exp (Real.log N / 3))
  (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)

include hj hj4 e hmax hN hVupper hprod

theorem typeIIShared_hb_native_column_M26 (q : ℕ) [NeZero q] (ξ : ZMod q) (τ : ℝ) (d n : ℕ)
    (hdn : 0 < d * n) (hdnN : (d * n : ℕ) ≤ N ^ (3 : ℕ)) :
    ‖sharedShortIntervalTwist q ξ
      (fun n ↦ star (mellinTwistedCoefficient τ (fun n ↦ hbRawShortColumn U j a box selection (d * n)) n)) n‖ ≤
      N ^ DITail.omega := by
  rw [sharedShortIntervalTwist_norm, norm_star, mellinTwistedCoefficient_norm]
  exact typeIIShared_hb_short_point_of_order_M26 U j a hj hj4 box selection e hmax hN hVupper hprod
    (d * n) hdn hdnN

theorem typeIIShared_hb_native_tagged_column_M26 (q : ℕ) [NeZero q] (ξ : ZMod q) (τ : ℝ)
    (d : ℕ) (Ns : Finset ℕ) (hNs : ∀ n ∈ Ns, 0 < d * n ∧ (d * n : ℕ) ≤ N ^ (3 : ℕ))
    (tag : ℕ → ℕ → ℕ → ℕ → Prop) (q₁ q₂ t n : ℕ) (hn : n ∈ Ns) :
    ‖if tag q₁ q₂ t n then sharedShortIntervalTwist q ξ
      (fun n ↦ star (mellinTwistedCoefficient τ (fun n ↦ hbRawShortColumn U j a box selection (d * n)) n)) n
      else 0‖ ≤ N ^ DITail.omega := by
  split_ifs
  · exact typeIIShared_hb_native_column_M26 U j a hj hj4 box selection e hmax hN hVupper hprod
      q ξ τ d n (hNs n hn).1 (hNs n hn).2
  · rw [norm_zero]
    exact Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _

end
end Erdos287.PairPrimeMoment
