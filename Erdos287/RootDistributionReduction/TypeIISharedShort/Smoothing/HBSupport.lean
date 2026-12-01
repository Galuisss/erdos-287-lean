import Erdos287.RootDistributionReduction.TypeIPlainRowBound
import Erdos287.RootDistributionReduction.HBBoxLengths

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def typeIISharedHBShortUpper (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ℕ :=
  boxSelectedLower box selectionᶜ * 2 ^ selectionᶜ.card

theorem typeIISharedHBShortUpper_pos (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    0 < typeIISharedHBShortUpper U j box selection := by
  unfold typeIISharedHBShortUpper boxSelectedLower
  exact Nat.mul_pos (prod_pos (fun _ _ => Nat.two_pow_pos _)) (Nat.two_pow_pos _)

theorem typeIISharedHBShortUpper_support (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) {v : ℕ}
    (hv : hbBoxRight U j box selection v ≠ 0) : v ≤ typeIISharedHBShortUpper U j box selection :=
  (dyadic_selected_product_support selectionᶜ (fun i => (HeathBrown.factors U j)[i.val]) box hv).2

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_hb_left_uniform_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm i T) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (u : ℕ)
    (hu : 0 < u) (huN : (u : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖(hbBoxLeft U j box selection u : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  simpa only [hbBoxRight, hbBoxLeft, compl_compl] using
    hb_right_plain_uniform_M26 A hD hN i hB hTN hBT U j hj hj4 box hbox selectionᶜ u hu huN

end
end Erdos287.PairPrimeMoment
