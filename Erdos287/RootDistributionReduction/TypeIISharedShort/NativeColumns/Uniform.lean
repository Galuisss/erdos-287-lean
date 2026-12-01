import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeColumns.Twisted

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
  (hband : (2 : ℝ) ^ (a + 1) ≤ N ^ (3 : ℕ))

include hj hj4 e hmax hN hVupper hprod hband

theorem typeIIShared_hb_short_uniform_point_M26 (n : ℕ) :
    ‖hbRawShortColumn U j a box selection n‖ ≤ N ^ DITail.omega := by
  by_cases hn : n ∈ Ico (2 ^ a) (2 ^ (a + 1))
  · have hr := mem_Ico.mp hn
    have hn0 : 0 < n := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ a) hr.1
    have hnN : (n : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (n : ℝ) ≤ (2 : ℝ) ^ (a + 1) by exact_mod_cast hr.2.le).trans hband
    exact typeIIShared_hb_short_point_of_order_M26 U j a hj hj4 box selection e hmax hN hVupper hprod n hn0 hnN
  · change ‖((if n ∈ Ico (2 ^ a) (2 ^ (a + 1)) then hbBoxRight U j box selection n else 0 : ℝ) : ℂ)‖ ≤ _
    rw [ite_eq_right hn, Complex.ofReal_zero, norm_zero]
    exact Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _

theorem typeIIShared_hb_native_uniform_column_M26 (q : ℕ) [NeZero q] (ξ : ZMod q) (τ : ℝ) (d n : ℕ) :
    ‖sharedShortIntervalTwist q ξ
      (fun n ↦ star (mellinTwistedCoefficient τ (fun n ↦ hbRawShortColumn U j a box selection (d * n)) n)) n‖ ≤
      N ^ DITail.omega := by
  rw [sharedShortIntervalTwist_norm, norm_star, mellinTwistedCoefficient_norm]
  exact typeIIShared_hb_short_uniform_point_M26 U j a hj hj4 box selection e hmax hN hVupper hprod hband (d * n)

theorem typeIIShared_hb_native_uniform_tagged_column_M26 (q : ℕ) [NeZero q] (ξ : ZMod q) (τ : ℝ)
    (d : ℕ) (tag : ℕ → ℕ → ℕ → ℕ → Prop) (q₁ q₂ t n : ℕ) :
    ‖if tag q₁ q₂ t n then sharedShortIntervalTwist q ξ
      (fun n ↦ star (mellinTwistedCoefficient τ (fun n ↦ hbRawShortColumn U j a box selection (d * n)) n)) n
      else 0‖ ≤ N ^ DITail.omega := by
  split_ifs
  · exact typeIIShared_hb_native_uniform_column_M26 U j a hj hj4 box selection e hmax hN hVupper hprod hband q ξ τ d n
  · rw [norm_zero]
    exact Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _

end
end Erdos287.PairPrimeMoment
