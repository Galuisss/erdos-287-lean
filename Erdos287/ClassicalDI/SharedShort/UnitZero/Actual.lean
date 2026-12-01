import Erdos287.ClassicalDI.SharedShort.UnitZero.Comparison
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.FullMass

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualPairCarrierUnitZero_shared_short_sum_le_physical_mass {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f : ℕ → ArithmeticFunction ℂ) (J : ℕ) (Aux WF C : Finset ℕ)
    (hf : ∀ s ∈ C, ∀ r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (hCpos : ∀ s ∈ C, 0 < s) (Amax Rmax : ℕ)
    (hAux : ∀ a ∈ Aux, a ≤ Amax) (hWF : ∀ r ∈ WF, r ≤ Rmax)
    (rPhi r Mshort : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ s ∈ C,
      ‖actualPairCarrierUnitZero (A := A) (e := e) (S := Aux) (T := WF) (short := s)
        P hN (f s) rPhi r M w L R (Icc 1 Mshort) (hbRawShortColumn U j a box selection)‖) ≤
      typeIISharedZeroPhysicalLabelMass (Dispersion.zeroModeFixedModulus A (e (.inl 0))) Amax Amax Rmax Rmax
        (sieveDimension + 2) J rPhi r Mshort C M w L R (hbRawShortColumn U j a box selection) := by
  apply sum_le_sum
  intro s hs
  exact (actualPairCarrierUnitZero_le_label_envelope
    (A := A) (e := e) (S := Aux) (T := WF) (short := s)
      P hN (f s) J (hf s hs) rPhi r Mshort hM w L R U j a box selection).trans
    (actualZeroLabelEnvelope_le_box (A := A) (e := e) (N := N) (S := Aux) (T := WF) (short := s)
      Amax Rmax hAux hWF (hCpos s hs) rPhi r Mshort J hM w L R U j a box selection)

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
