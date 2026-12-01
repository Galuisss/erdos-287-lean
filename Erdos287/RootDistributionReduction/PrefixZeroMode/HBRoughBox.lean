import Erdos287.RootDistributionReduction.PrefixZeroMode.HBFactorData
import Erdos287.RootDistributionReduction.PrefixZeroMode.RoughBoxes

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

/-- Enumerating the actual selected factors gives one genuine rough box, with every μ cutoff. -/
theorem hb_selected_roughBox {k : ℕ} (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (S : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ S) :
    ∃ kind : Fin (k + 1) → RoughFactors.Kind, ∃ cap : Fin (k + 1) → ℕ,
      (∀ i, cap i ≤ 2 ^ (box (e i).val + 1) - 1) ∧
      ∀ w A Z n,
        (if A ≤ n ∧ n ≤ Z then
          (roughArithmetic w (∏ i ∈ S,
            dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)) n : ℂ) else 0) =
          (roughBoxOfData kind (fun i ↦ 2 ^ box (e i).val) cap).coefficient w A Z n := by
  have hdata (i : Fin (k + 1)) := hb_rough_factor_data U j (box (e i).val)
    (List.getElem_mem (e i).val.isLt)
  choose kind cap hcap hvalues using hdata
  refine ⟨kind, cap, hcap, ?_⟩
  intro w A Z n
  have hprod : roughArithmetic w (∏ i ∈ S,
      dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)) =
      ∏ i : Fin (k + 1), roughArithmetic w
        (dyadicArithmeticFactor (HeathBrown.factors U j)[(e i).val.val] (box (e i).val)) := by
    rw [roughArithmetic_prod, ← prod_coe_sort]
    exact (Equiv.prod_comp e (fun i : S ↦ roughArithmetic w
      (dyadicArithmeticFactor (HeathBrown.factors U j)[i.val.val] (box i.val)))).symm
  rw [hprod]
  exact arithmetic_product_eq_roughBox kind (fun i ↦ 2 ^ box (e i).val) cap
    (fun i ↦ Nat.one_le_two_pow) w _ (fun i n ↦ hvalues i w n) A Z n

theorem hbBoxRight_roughBox {k : ℕ} (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ)) :
    ∃ kind : Fin (k + 1) → RoughFactors.Kind, ∃ cap : Fin (k + 1) → ℕ,
      (∀ i, cap i ≤ 2 ^ (box (e i).val + 1) - 1) ∧
      ∀ w A Z n,
        (if A ≤ n ∧ n ≤ Z then (roughArithmetic w (hbBoxRight U j box selection) n : ℂ) else 0) =
          (roughBoxOfData kind (fun i ↦ 2 ^ box (e i).val) cap).coefficient w A Z n :=
  hb_selected_roughBox U j box selectionᶜ e

end

end Erdos287.PairPrimeMoment
