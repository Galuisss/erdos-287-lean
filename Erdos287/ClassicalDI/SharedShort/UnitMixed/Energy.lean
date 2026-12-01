import Erdos287.ClassicalDI.SharedShort.UnitMixed.Payment
import Erdos287.ClassicalDI.SharedShort.UnitMixed.Connector
import Erdos287.ClassicalDI.SharedShort.UnitMixed.Scale

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

/-- Complete original unit nonzero minus its unchanged native TT family, with the actual outer columns. -/
theorem actualSharedWFWindow_mixed_error_energy_M0 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M V Y : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hM1 : 1 ≤ M) (hY : 0 < Y)
    (Aux T C : Finset ℕ) (f : ℕ → ArithmeticFunction ℂ) (Jf : ℕ)
    (hf : ∀ s ∈ C, ∀ r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ Jf)
    (hJf : Jf + 1 ≤ 3000000000000000000)
    (g : ArithmeticFunction ℂ) (Jg : ℕ) (hJg : Jg ≤ sieveDimension)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ Jg)
    (S : ℕ) (hS : 0 < S) (hC : C ⊆ Ico S (2 * S))
    (hSN : ((2 * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hAux : Aux ⊆ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)) (L R : ℝ)
    (HU j a B : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (hMV : 4 * M * V ≤ 10 * Y)
    (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hfactor : box ∈ factorBoxVectors (HeathBrown.factors HU j).length B)
    (U : Finset ℕ) (hU : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 4 * M)
    (hMN : 4 * M ≤ N ^ (3 : ℕ)) (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
      ‖(∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else actualPairCarrierUnitFrequency
        (A := A) (e := e) (S := Aux) (T := T) (short := s) P hN (f s)
        DICutoff.order DICutoff.order hM (Y * N ^ (-typeISmoothingExponent)) L R
        (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) h) -
        actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := T) P hN f C
          (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) (fun _ _ _ _ _ => True)
          DICutoff.order DICutoff.order hM (Y * N ^ (-typeISmoothingExponent)) L R‖ ≤
      (M * V) ^ 2 / (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * N ^ (-1 / 10 : ℝ) := by
  have he := actualSharedWFWindow_nonSquare_energy_M0 A e hD hN hM hM1 hY
    Aux T C f Jf hf hJf g Jg hJg hg S hS hC hSN hAux hT P hP L R
    HU j a B box selection hk eHB hmax hVupper hprod hVN hMV hB hj hj4 hfactor U hU hMN hBN hMl
  apply le_trans _ he
  exact mul_le_mul_of_nonneg_left
    (actualUnitNonzero_sub_rootFamily_norm (A := A) (e := e) (Aux := Aux) (T := T) P hN f C (Icc 1 ⌊2 * V⌋₊)
      (hbRawShortColumn HU j a box selection) DICutoff.order DICutoff.order hM
      (Y * N ^ (-typeISmoothingExponent)) L R) (by positivity)

/-- Actual complete mixed/comparison error after the first-Cauchy square root on the marked scale. -/
theorem actualSharedWFWindow_mixed_error_sqrt_marked_M0 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M V Y : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hM1 : 1 ≤ M) (hY : 0 < Y)
    (Aux T C : Finset ℕ) (f : ℕ → ArithmeticFunction ℂ) (Jf : ℕ)
    (hf : ∀ s ∈ C, ∀ r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ Jf)
    (hJf : Jf + 1 ≤ 3000000000000000000)
    (g : ArithmeticFunction ℂ) (Jg : ℕ) (hJg : Jg ≤ sieveDimension)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ Jg)
    (S : ℕ) (hS : 0 < S) (hC : C ⊆ Ico S (2 * S))
    (hSN : ((2 * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hAux : Aux ⊆ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)) (L R : ℝ)
    (HU j a B : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (hMV : 4 * M * V ≤ 10 * Y)
    (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hfactor : box ∈ factorBoxVectors (HeathBrown.factors HU j).length B)
    (U : Finset ℕ) (hU : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 4 * M)
    (hMN : 4 * M ≤ N ^ (3 : ℕ)) (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M)
    (x : ℝ) (hxN : N ≤ x) (hx : x ≤ 100 * A.modulus * N) :
    Real.sqrt ((∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
      ‖(∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else actualPairCarrierUnitFrequency
        (A := A) (e := e) (S := Aux) (T := T) (short := s) P hN (f s)
        DICutoff.order DICutoff.order hM (Y * N ^ (-typeISmoothingExponent)) L R
        (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) h) -
        actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := T) P hN f C
          (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) (fun _ _ _ _ _ => True)
          DICutoff.order DICutoff.order hM (Y * N ^ (-typeISmoothingExponent)) L R‖) ≤
      M * V / Real.sqrt (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have he := actualSharedWFWindow_mixed_error_energy_M0 A e hD hN hM hM1 hY
    Aux T C f Jf hf hJf g Jg hJg hg S hS hC hSN hAux hT P hP L R
    HU j a B box selection hk eHB hmax hVupper hprod hVN hMV hB hj hj4 hfactor U hU hMN hBN hMl
  have hV : 0 ≤ V := by
    have hp : 0 ≤ ∏ i, (2 : ℝ) ^ box (eHB i).val := by positivity
    linarith only [hprod, hp]
  have hF : (0 : ℝ) < Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))
  apply (nonSquare_energy_sqrt (Threshold.pos_of_quarter_le hN) hM.le hV hF he).trans
  exact mul_le_mul_of_nonneg_left (nonSquare_power_decay_marked_M0 A hD hN hxN hx) (by positivity)

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
