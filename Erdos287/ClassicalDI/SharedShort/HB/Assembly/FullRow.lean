import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Cauchy
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Energy
import Erdos287.ClassicalDI.SharedShort.UnitMixed.Energy

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The complete physical zero and mixed/comparison terms are paid on the original HB row. -/
theorem actualWFRow_window_subexp_of_root_family_M0 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N V M : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (J : ℕ) (hJ : J ≤ sieveDimension)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ J)
    (Aux WF C : Finset ℕ) (S Amax Rmax : ℕ) (hS : 0 < S)
    (hC : C ⊆ Ico S (2 * S))
    (hAux : ∀ a ∈ Aux, a ≤ Amax) (hWF : ∀ r ∈ WF, r ≤ Rmax)
    (hSN : ((2 * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hAN : (Amax : ℝ) ≤ N ^ (3 : ℕ))
    (hRN : (Rmax : ℝ) ≤ N ^ (3 : ℕ))
    (hSV : (S : ℝ) ≤ V * N ^ (-(1 / 20000000000 : ℝ)))
    (HU j a B : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (eHB i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hfactor : box ∈ factorBoxVectors (HeathBrown.factors HU j).length B)
    (U : Finset ℕ) (hU : ∀ u ∈ U, M ≤ (u : ℝ) ∧ (u : ℝ) ≤ 4 * M)
    (hM : 0 < M) (hMN : 4 * M ≤ N ^ (3 : ℕ))
    (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hAuxP : Aux = P.image Prod.snd) (Y : ℕ) (hY : 5 * M ≤ (Y : ℝ))
    (x : ℝ) (hxN : N ≤ x) (hx : x ≤ 100 * A.modulus * N)
    (hMV : M * V ≤ x) (hM1 : 1 ≤ M) (Ylen : ℝ) (hYlen : 0 < Ylen)
    (hMVlen : 4 * M * V ≤ 10 * Ylen) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M)
    (hJmixed : J + 1 ≤ 3000000000000000000)
    (hAuxCarrier : Aux ⊆ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWFactual : ∀ q ∈ WF, 0 < q ∧ (q : ℝ) ≤ N)
    (hPactual : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (hr : r = DICutoff.order) (hwidth : w = Ylen * N ^ (-typeISmoothingExponent))
    (hTT : ‖actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN
      (fun s => coprimeWFFactor f s) C (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection)
      (fun _ _ _ _ _ => True) DICutoff.order r hM w L R‖ ≤
      (x * V / S) * x ^ (-(τ / 4)) + (M * V ^ 2 / S) *
        (2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16))) :
    ‖actualWFRow A e N hN P f g C U WF (Icc 1 ⌊2 * V⌋₊)
      (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j a box selection))‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) := by
  subst r
  subst w
  have hx0 := (Threshold.pos_of_quarter_le hN).trans_le hxN
  have hV : 0 ≤ V := (Real.exp_pos _).le.trans hVlower
  have hSreal : (0 : ℝ) < S := by exact_mod_cast hS
  have hrelative : M * V ^ 2 / S ≤ x * V / S := by
    apply div_le_div_of_nonneg_right _ hSreal.le
    nlinarith only [mul_le_mul_of_nonneg_right hMV hV]
  have hroot := hTT.trans (show (x * V / S) * x ^ (-(τ / 4)) + (M * V ^ 2 / S) *
      (2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) ≤
      (x * V / S) * (x ^ (-(τ / 4)) + 2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) by
    nlinarith only [mul_le_mul_of_nonneg_right hrelative
      (show 0 ≤ 2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) by positivity)])
  have hTTpaid := (mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) by positivity)).trans
    (actual_outer_root_family_normalization_M0 hN hM.le hV hxN hMV (by positivity)
      g J hJ hg C S hS hC hSN HU j B hB hj hj4 box hfactor selection U
      (fun u hu => ⟨by exact_mod_cast hM.trans_le (hU u hu).1, (hU u hu).2⟩) hMN hBN)
  have hmixed := UnitMixed.actualSharedWFWindow_mixed_error_energy_M0 A e hD hN hM hM1 hYlen
    Aux WF C (fun s => coprimeWFFactor f s) J
    (fun s hs q => (coprimeWFFactor_norm f s q).trans (hf q)) hJmixed
    g J hJ hg S hS hC hSN hAuxCarrier hWFactual P hPactual L R
    HU j a B box selection hk eHB hmax hVupper hprod hVN hMVlen hB hj hj4 hfactor U
    (fun u hu => ⟨by exact_mod_cast hM.trans_le (hU u hu).1, (hU u hu).2⟩) hMN hBN hMl
  have hF : (1 : ℝ) ≤ Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))
  have henergy := nonzero_energy_combine hN hxN hM.le hV hMV hF (by positivity) (by positivity)
    (mixed_power_le_marked_sixteenth_M0 A hD hN hxN hx) hTTpaid hmixed
  exact actualWFRow_window_subexp_of_energy_M0 A e hD hN P f g J hJ hf hg
    Aux WF C S Amax Rmax hS hC hAux hWF hSN hAN hRN hSV
    HU j a B box selection hk eHB hmax hVlower hVupper hprod hbox hVN hB hj hj4 hfactor
    U hU hM hMN hBN DICutoff.order hw L R hAuxP Y hY x hxN hx hMV henergy

end
end Erdos287.ClassicalDI.SharedShort.HB
