import Erdos287.ClassicalDI.SharedShort.UnitZero.Actual
import Erdos287.ClassicalDI.SharedShort.UnitZero.FullPayment
import Erdos287.ClassicalDI.SharedShort.UnitZero.FixedModulus

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualPairCarrierUnitZero_shared_short_sum_M0 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f : ℕ → ArithmeticFunction ℂ) (J : ℕ) (hJ : J ≤ sieveDimension)
    (Aux WF C : Finset ℕ) (S Smax Amax Rmax : ℕ) (hS : 0 < S)
    (hC : C ⊆ Icc 1 Smax) (hCS : ∀ s ∈ C, S ≤ s)
    (hf : ∀ s ∈ C, ∀ r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (hAux : ∀ a ∈ Aux, a ≤ Amax) (hWF : ∀ r ∈ WF, r ≤ Rmax)
    (hSN : (Smax : ℝ) ≤ N ^ (3 : ℕ)) (hAN : (Amax : ℝ) ≤ N ^ (3 : ℕ))
    (hRN : (Rmax : ℝ) ≤ N ^ (3 : ℕ))
    (hSV : (S : ℝ) ≤ V * N ^ (-(1 / 20000000000 : ℝ)))
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (eHB i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 ≤ M) (hw : 0 < w) (L R : ℝ) :
    (∑ s ∈ C,
      ‖actualPairCarrierUnitZero (A := A) (e := e) (S := Aux) (T := WF) (short := s)
        P hN (f s) rPhi r M w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection)‖) ≤
      M * V ^ 2 / ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * S) *
        (Real.exp (-Real.sqrt (Real.log N) / 8) + N ^ (-(1 / 40000000000 : ℝ))) := by
  exact (actualPairCarrierUnitZero_shared_short_sum_le_physical_mass A e hN P f J Aux WF C hf
    (fun s hs => (mem_Icc.mp (hC hs)).1) Amax Rmax hAux hWF rPhi r ⌊2 * V⌋₊ hM w L R
      U j a box selection).trans
    (typeIISharedZeroPhysicalLabelMass_M0 hk U j a box selection eHB hmax hN hVlower hVupper
      hprod hbox hVN (Dispersion.zeroModeFixedModulus A (e (.inl 0))) S Smax Amax Amax Rmax Rmax J r rPhi
      (Dispersion.zeroModeFixedModulus_pos A _) hS C hC hCS hSV (fixed_modulus_log_budget A hD _)
      hJ hSN hAN hAN hRN hRN hM hw L R)

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
