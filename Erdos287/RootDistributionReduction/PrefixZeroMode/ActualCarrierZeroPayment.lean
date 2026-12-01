import Erdos287.RootDistributionReduction.PrefixZeroMode.FullPhysicalMass
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualPairCarrierUnitZero_short_sum_le_physical_mass {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ)
    (J : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ J)
    (Aux WF C : Finset ℕ) (Smax Amax Rmax : ℕ) (hC : C ⊆ Icc 1 Smax)
    (hAux : ∀ a ∈ Aux, a ≤ Amax) (hWF : ∀ r ∈ WF, r ≤ Rmax)
    (rPhi r Mshort : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2 *
      ‖actualPairCarrierUnitZero (A := A) (e := e) (S := Aux) (T := WF) (short := s)
        P hN f rPhi r M w L R (Icc 1 Mshort) (hbRawShortColumn U j a box selection)‖) ≤
      zeroModePhysicalLabelMass (zeroModeFixedModulus A (e (.inl 0))) Smax Amax Amax Rmax Rmax
        (sieveDimension + 2) J rPhi r Mshort M w L R (hbRawShortColumn U j a box selection) := by
  let K := fun s : ℕ ↦ ∑ a₁ ∈ Icc 1 Amax, ∑ a₂ ∈ Icc 1 Amax,
    ∑ r₂ ∈ Icc 1 Rmax, ∑ r₁ ∈ Icc 1 Rmax,
      zeroModeLabelPairKernel (zeroModeFixedModulus A (e (.inl 0)) * s) (sieveDimension + 2) J
        rPhi r Mshort M w L R (hbRawShortColumn U j a box selection) (a₁, r₁) (a₂, r₂)
  have hK (s : ℕ) (hs : s ∈ Icc 1 Smax) : 0 ≤ K s := by
    apply sum_nonneg
    intro a₁ ha₁
    apply sum_nonneg
    intro a₂ ha₂
    apply sum_nonneg
    intro r₂ hr₂
    apply sum_nonneg
    intro r₁ hr₁
    exact zeroModeLabelPairKernel_nonneg _ _ _ _ _ _
      (Nat.mul_pos (zeroModeFixedModulus_pos A _) (mem_Icc.mp hs).1) hM w L R _ _ _
      (mem_Icc.mp ha₂).1 (mem_Icc.mp hr₂).1
  calc
    _ ≤ ∑ s ∈ C, (s.divisors.card : ℝ) ^ (2 * J) * K s := by
      apply sum_le_sum
      intro s hs
      have hpoint := (actualPairCarrierUnitZero_le_label_envelope
        (A := A) (e := e) (S := Aux) (T := WF) (short := s)
          P hN f J hf rPhi r Mshort hM w L R U j a box selection).trans
        (actualZeroLabelEnvelope_le_box (A := A) (e := e) (N := N) (S := Aux) (T := WF) (short := s)
          Amax Rmax hAux hWF (mem_Icc.mp (hC hs)).1 rPhi r Mshort J hM w L R U j a box selection)
      have hsf : ‖squarefreeArithmeticFactor g s‖ ^ (2 : ℕ) ≤ (s.divisors.card : ℝ) ^ (2 * J) := by
        apply (pow_le_pow_left₀ (norm_nonneg _) ((squarefreeArithmeticFactor_norm g s).trans (hg s)) 2).trans_eq
        rw [← pow_mul]
        congr 1
        omega
      exact mul_le_mul hsf hpoint (norm_nonneg _) (by positivity)
    _ ≤ ∑ s ∈ Icc 1 Smax, (s.divisors.card : ℝ) ^ (2 * J) * K s :=
      sum_le_sum_of_subset_of_nonneg hC (fun s hs _ ↦ mul_nonneg (by positivity) (hK s hs))
    _ = _ := rfl

theorem actualPairCarrierUnitZero_short_sum_M26 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ)
    (J : ℕ) (hJ : J ≤ sieveDimension)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ J)
    (Aux WF C : Finset ℕ) (Smax Amax Rmax : ℕ) (hC : C ⊆ Icc 1 Smax)
    (hAux : ∀ a ∈ Aux, a ≤ Amax) (hWF : ∀ r ∈ WF, r ≤ Rmax)
    (hSN : (Smax : ℝ) ≤ N ^ (3 : ℕ)) (hAN : (Amax : ℝ) ≤ N ^ (3 : ℕ))
    (hRN : (Rmax : ℝ) ≤ N ^ (3 : ℕ))
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hbk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (eHB i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 ≤ M) (hw : 0 < w) (L R : ℝ) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2 *
      ‖actualPairCarrierUnitZero (A := A) (e := e) (S := Aux) (T := WF) (short := s)
        P hN f rPhi r M w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection)‖) ≤
      M * V ^ 2 / zeroModeFixedModulus A (e (.inl 0)) *
        (Real.exp (-Real.sqrt (Real.log N) / 4) + N ^ (-(1 / 100 : ℝ))) := by
  exact (actualPairCarrierUnitZero_short_sum_le_physical_mass A e hN P f g J hf hg Aux WF C
    Smax Amax Rmax hC hAux hWF rPhi r ⌊2 * V⌋₊ hM w L R U j a box selection).trans
    (hbRaw_zeroModePhysicalLabelMass_M26 hbk U j a box selection eHB hmax hN hVlower hVupper
      hprod hbox hVN (zeroModeFixedModulus A (e (.inl 0))) Smax Amax Amax Rmax Rmax J r rPhi
      (zeroModeFixedModulus_pos A _) (zeroModeFixedModulus_log_budget A hD _) hJ
      hSN hAN hAN hRN hRN hw hM L R)

end

end Erdos287.PairPrimeMoment
