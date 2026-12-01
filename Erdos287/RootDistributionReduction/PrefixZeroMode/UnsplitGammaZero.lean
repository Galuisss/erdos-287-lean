import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierZeroPayment
import Erdos287.RootDistributionReduction.GammaLargeCoefficient

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualPairCarrierUnitZero_one_M26 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ)) (f : ArithmeticFunction ℂ)
    (J : ℕ) (hJ : J ≤ sieveDimension) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ J)
    (Aux WF : Finset ℕ) (Amax Rmax : ℕ)
    (hAux : ∀ aux ∈ Aux, aux ≤ Amax) (hWF : ∀ q ∈ WF, q ≤ Rmax)
    (hAN : (Amax : ℝ) ≤ N ^ (3 : ℕ)) (hRN : (Rmax : ℝ) ≤ N ^ (3 : ℕ))
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hbk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (eHB i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 ≤ M) (hw : 0 < w) (L R : ℝ) :
    ‖actualPairCarrierUnitZero (A := A) (e := e) (S := Aux) (T := WF) (short := 1)
      P hN f rPhi r M w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection)‖ ≤
      M * V ^ 2 / zeroModeFixedModulus A (e (.inl 0)) *
        (Real.exp (-Real.sqrt (Real.log N) / 4) + N ^ (-(1 / 100 : ℝ))) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hS : ((1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by simpa only [Nat.cast_one] using one_le_pow₀ hN1
  have hg (s : ℕ) : ‖(1 : ArithmeticFunction ℂ) s‖ ≤ (s.divisors.card : ℝ) ^ J := by
    rw [ArithmeticFunction.one_apply]
    by_cases hs : s = 1
    · subst s
      simp only [ite_true, norm_one, Nat.divisors_one, card_singleton, Nat.cast_one, one_pow, le_refl]
    · simp only [hs, ite_false, norm_zero]
      positivity
  have hh := actualPairCarrierUnitZero_short_sum_M26 A e hD hN P f 1 J hJ hf hg Aux WF {1}
    1 Amax Rmax (by simp only [singleton_subset_iff, mem_Icc, le_refl, and_self]) hAux hWF hS hAN hRN
    U j a box selection hbk eHB hmax hVlower hVupper hprod hbox hVN rPhi r hM hw L R
  simpa only [sum_singleton, squarefreeArithmeticFactor_apply, squarefree_one, ite_true,
    ArithmeticFunction.one_apply, norm_one, one_pow, one_mul] using hh

theorem gammaLargeCoefficient_divisor_six_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    ‖gammaLargeCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ (6 : ℕ) := by
  rw [gammaLargeCoefficient_apply]
  split_ifs
  · exact actualRhoTwoStageCoefficient_divisor_bound_M26 A e N hN L R q
  · simp only [norm_zero]
    positivity

def actualGammaPairCarrierUnitZero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))
    (rPhi r : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  actualPairCarrierUnitZero (A := A) (e := e)
    (S := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T := fusedSieveCarrier N) (short := 1) P hN (gammaLargeCoefficient A e N hN L₀ R₀)
    rPhi r M w L R V β

theorem actualGammaPairCarrierUnitZero_M26 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hbk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (eHB i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 ≤ M) (hw : 0 < w) (L R : ℝ) :
    ‖actualGammaPairCarrierUnitZero A e hN L₀ R₀ P rPhi r M w L R (Icc 1 ⌊2 * V⌋₊)
      (hbRawShortColumn U j a box selection)‖ ≤
      M * V ^ 2 / zeroModeFixedModulus A (e (.inl 0)) *
        (Real.exp (-Real.sqrt (Real.log N) / 4) + N ^ (-(1 / 100 : ℝ))) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hτ : (6 : ℕ) ≤ sieveDimension := (by norm_num : 6 ≤ 26).trans sieveDimension_ge_26
  have hsmall : N ^ (2 * sieveDelta) ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])
  have hlevel : N ^ (27 / 50 : ℝ) ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  apply actualPairCarrierUnitZero_one_M26 A e hD hN P (gammaLargeCoefficient A e N hN L₀ R₀)
    6 hτ (gammaLargeCoefficient_divisor_six_bound A e N hN L₀ R₀)
    _ _ ⌊N ^ (3 : ℕ)⌋₊ ⌊N ^ (3 : ℕ)⌋₊ _ _ (Nat.floor_le (by positivity))
    (Nat.floor_le (by positivity)) U j a box selection hbk eHB hmax hVlower hVupper hprod hbox hVN
    rPhi r hM hw L R
  · intro aux haux
    obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
    have hh := mem_product.mp hp
    exact Nat.le_floor ((retained_merged_label_bound e (one_lt_of_M26_quarter_le hN) hh.1 hh.2).trans hsmall)
  · intro q hq
    exact Nat.le_floor ((fusedSieveCarrier_bounds hN1 hq).2.trans hlevel)

end

end Erdos287.PairPrimeMoment
