import Erdos287.ClassicalDI.SharedShort.UnitZero.ActualPayment
import Erdos287.ClassicalDI.SharedShort.UnitZero.OuterMass
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.EnergyBudget

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Complete zero-frequency branch of the original first Cauchy inequality. -/
theorem actualWFRow_zero_energy_M0 {n k : ℕ}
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
    (U : Finset ℕ) (hU : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 4 * M)
    (hM : 0 ≤ M) (hMN : 4 * M ≤ N ^ (3 : ℕ))
    (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
      (∑ s ∈ C,
        ‖actualPairCarrierUnitZero (A := A) (e := e) (S := Aux) (T := WF) (short := s)
          P hN (coprimeWFFactor f s) rPhi r M w L R
          (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection)‖) ≤
      (M * V) ^ 2 / (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        Real.exp (-Real.sqrt (Real.log N) / 16) := by
  have hC' : C ⊆ Icc 1 (2 * S) := by
    intro s hs
    have hh := mem_Ico.mp (hC hs)
    exact mem_Icc.mpr ⟨hS.trans_le hh.1, hh.2.le⟩
  have hG := squarefree_outer_mass_M0 hN g J hJ hg C S hS hC hSN
  have hA := hb_left_outer_mass_M0 hN hM HU j B hB hj hj4 box hfactor selection U hU hMN hBN
  have hZ := actualPairCarrierUnitZero_shared_short_sum_M0 A e hD hN P
    (fun s => coprimeWFFactor f s) J hJ Aux WF C S (2 * S) Amax Rmax hS hC'
    (fun s hs => (mem_Ico.mp (hC hs)).1)
    (fun s hs r => (coprimeWFFactor_norm f s r).trans (hf r)) hAux hWF hSN hAN hRN hSV
    HU j a box selection hk eHB hmax hVlower hVupper hprod hbox hVN rPhi r hM hw L R
  have hNrpow : N ^ (-(1 / 40000000000 : ℝ)) = Real.exp (-(1 / 40000000000 : ℝ) * Real.log N) := by
    rw [Real.rpow_def_of_pos (Threshold.pos_of_quarter_le hN)]
    congr 1
    ring
  rw [hNrpow] at hZ
  apply typeIIShared_zero_cauchy_budget _ hM (by exact_mod_cast hS)
    (by exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0)))
    (sum_nonneg fun u hu => sq_nonneg _)
    (sum_nonneg fun s hs => norm_nonneg _) hG hA hZ
  have hh := Deletion.Generic.log_ge_one_e24_of_quarter hN
  norm_num at hh ⊢
  exact hh

/-- The square root keeps the actual fixed-modulus denominator and the Cauchy decay. -/
theorem zero_energy_sqrt {v M V F E : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hF : 0 < F)
    (hE : E ≤ (M * V) ^ 2 / F * Real.exp (-Real.sqrt v / 16)) :
    Real.sqrt E ≤ M * V / Real.sqrt F * Real.exp (-Real.sqrt v / 32) := by
  have hR : 0 ≤ M * V / Real.sqrt F * Real.exp (-Real.sqrt v / 32) := by positivity
  apply (Real.sqrt_le_iff).mpr ⟨hR, ?_⟩
  apply hE.trans_eq
  have hs : (Real.sqrt F) ^ 2 = F := Real.sq_sqrt hF.le
  have he : Real.exp (-Real.sqrt v / 16) = (Real.exp (-Real.sqrt v / 32)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [he, mul_pow, div_pow, hs]

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
