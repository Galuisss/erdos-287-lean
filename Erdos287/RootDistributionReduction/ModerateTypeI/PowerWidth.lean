import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem hb_typeI_selected_scale_lower {N σ : ℝ} (hN : 1 ≤ N)
    {block j : ℕ} (hNx : N ≤ FactorableUpper.dyadicUpper block) (hσ : 1 / 4 ≤ σ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length)
    (hsel : hbBoxOuterSelection σ block j box = {i}) :
    N ^ (1 / 4 : ℝ) ≤ (2 ^ box i : ℕ) := by
  have hx : (1 : ℝ) < FactorableUpper.dyadicUpper block := by
    have hh : 1 ≤ (2 : ℕ) ^ block := Nat.one_le_two_pow
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (show 1 < 2 ^ block * 2 by omega)
  obtain ⟨a, ha, haj, has⟩ := hb_typeI_outer_selection box hI
  have hai : a = i := singleton_injective (ha.symm.trans hsel)
  subst a
  calc
    _ ≤ (FactorableUpper.dyadicUpper block : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hNx (by norm_num)
    _ ≤ (FactorableUpper.dyadicUpper block : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hx.le hσ
    _ ≤ (FactorableUpper.dyadicUpper block : ℝ) ^ boxFactorExponent (FactorableUpper.dyadicUpper block) box i :=
      Real.rpow_le_rpow_of_exponent_le hx.le has
    _ = _ := by
      simpa only [sum_singleton, boxSelectedLower, prod_singleton] using boxSelectedLower_eq_rpow hx box {i}

attribute [local irreducible] sieveDimension M26

theorem gammaUnitHBBoxOnPairs_powerWidth_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T X Y : ℕ) (hTN : (T : ℝ) ≤ 10 * N) (hYT : Y ≤ A.primeForm (e (.inl 0)) T)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) T)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ‖gammaUnitHBBoxOnPairs A e N hN f S σ block j box X Y -
        actualTypeILongSmooth A e N hN f S r (typeILongWidth N (2 ^ box i))
          (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
          (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
          (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (typeILongLower X block (box i)) (typeILongUpper Y block (box i))‖ ≤
        N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  let i₀ := Classical.choose hI
  have hsel₀ : hbBoxOuterSelection σ block j box = {i₀} := by
    simp only [hbBoxOuterSelection, ite_eq_left hI, hbBoxSelection, dite_eq_left hI, i₀]
  have hw := typeILongWidth_pos (pos_of_M26_quarter_le hN) (Nat.two_pow_pos (box i₀))
  obtain ⟨i, hi, hsel, hb⟩ := gammaUnitHBBoxOnPairs_longSmoothing_M26 A e hD hN f hf S hS
    T X Y hTN hYT σ block j hj hj4 box hbox hI r hw
  have hii : i = i₀ := singleton_injective (hsel.symm.trans hsel₀)
  subst i
  refine ⟨i₀, hi, hsel, hb.trans ?_⟩
  apply typeILongWidth_boundary_budget_M26 hN
  · exact hb_typeI_selected_scale_lower (one_lt_of_M26_quarter_le hN).le hNx hσ box hI i₀ hsel
  · exact (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) T by exact_mod_cast hYT).trans
      (primeForm_endpoint_bounds_M26 A hD hN _ hTN)

end

end Erdos287.PairPrimeMoment
