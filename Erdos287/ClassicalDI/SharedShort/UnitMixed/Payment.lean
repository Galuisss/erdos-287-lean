import Erdos287.ClassicalDI.SharedShort.UnitMixed.Band
import Erdos287.ClassicalDI.SharedShort.UnitZero.OuterMass
import Erdos287.ClassicalDI.Dispersion.TemplateScale

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem sharedMixed_fixed_scale_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) ≤ N ^ DITail.omega := by
  simpa only [Dispersion.zeroModeFixedModulus, Nat.cast_mul, DITail.omega] using
    Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))

/-- The original outer columns pay both full mixed series and the comparison series. -/
theorem actualSharedWFWindow_nonSquare_energy_M0 {n k : ℕ}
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
      (∑ s ∈ C, actualSharedNonSquareMass (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        P hN (f s) DICutoff.order DICutoff.order hM
        (Y * N ^ (-typeISmoothingExponent)) L R (Icc 1 ⌊2 * V⌋₊)
        (hbRawShortColumn HU j a box selection)) ≤
      (M * V) ^ 2 / (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * N ^ (-1 / 10 : ℝ) := by
  have hC' : C ⊆ Icc 1 (2 * S) := by
    intro s hs
    have hh := mem_Ico.mp (hC hs)
    exact mem_Icc.mpr ⟨hS.trans_le hh.1, hh.2.le⟩
  have hCS (s : ℕ) (hs : s ∈ C) : S ≤ s := (mem_Ico.mp (hC hs)).1
  have hsN (s : ℕ) (hs : s ∈ C) : (s : ℝ) ≤ N ^ (3 : ℕ) :=
    (show (s : ℝ) ≤ ((2 * S : ℕ) : ℝ) by exact_mod_cast (mem_Icc.mp (hC' hs)).2).trans hSN
  have hG := UnitZero.squarefree_outer_mass_M0 hN g Jg hJg hg C S hS hC hSN
  have hA := UnitZero.hb_left_outer_mass_M0 hN hM.le HU j B hB hj hj4 box hfactor selection U hU hMN hBN
  have hZ := actualSharedNonSquareMass_band_M0 (A := A) (e := e) (N := N) (Aux := Aux) (T := T)
    hD hN hM hM1 hY C S hS hC' hCS hsN f Jf hf hJf hAux hT P hP L R
    HU j a box selection hk eHB hmax hVupper hprod hVN hMV
  exact sharedMixed_cauchy_budget_M26 (Threshold.legacy_quarter_le hN) hM
    (by exact_mod_cast hS) (by exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0)))
    (sharedMixed_fixed_scale_M0 A e hD hN) hMl
    (sum_nonneg fun u hu => sq_nonneg _)
    (sum_nonneg fun s hs => by unfold actualSharedNonSquareMass; positivity) hG hA hZ

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
