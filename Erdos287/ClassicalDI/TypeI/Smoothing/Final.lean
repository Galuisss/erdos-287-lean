import Erdos287.ClassicalDI.TypeI.Smoothing.Poisson

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualUnitHBBoxOnPairs_jointPoisson_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (T₀ X Y : ℕ) (hY0 : 0 < Y) (hTN : (T₀ : ℝ) ≤ 40 * N)
    (hYT : Y ≤ A.primeForm (e (.inl 0)) T₀)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) T₀)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ∃ hM : 2 ≤ 2 ^ box i,
        ‖actualUnitHBBoxOnPairs A e N hN1 f S σ block j box X Y -
          actualTypeIJointHBPoisson A e N hN1 f S σ block j box i hM r X Y‖ ≤
          N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  intro hN1
  obtain ⟨i, hi, hsel, hb⟩ := actualUnitHBBoxOnPairs_jointSmoothing_M0 A e hD hN f hf
    T hT S hS T₀ X Y hY0 hTN hYT σ hσ block j hNx hj hj4 box hbox hI r
  have hsmall : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN)
      (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  have htwo : (2 : ℝ) ≤ N ^ (1 / 4 : ℝ) := hsmall.trans
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  have hM : 2 ≤ (2 : ℕ) ^ box i := by
    exact_mod_cast htwo.trans (hb_typeI_selected_scale_lower hN1.le hNx hσ box hI i hsel)
  refine ⟨i, hi, hsel, hM, ?_⟩
  rwa [actualTypeIJointSmooth_eq_hbPoisson A e N hN1 f S σ block j box i hM r X Y hY0] at hb

theorem actualUnitHBBoxOnPairs_bound_via_jointPoisson_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (T₀ X Y : ℕ) (hY0 : 0 < Y) (hTN : (T₀ : ℝ) ≤ 40 * N)
    (hYT : Y ≤ A.primeForm (e (.inl 0)) T₀)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) T₀)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ∃ hM : 2 ≤ 2 ^ box i,
        ‖actualUnitHBBoxOnPairs A e N hN1 f S σ block j box X Y‖ ≤
          N ^ (1 - typeISmoothingExponent / 2) +
            ‖actualTypeIJointHBPoisson A e N hN1 f S σ block j box i hM r X Y‖ := by
  classical
  intro hN1
  obtain ⟨i, hi, hsel, hM, hb⟩ := actualUnitHBBoxOnPairs_jointPoisson_M0 A e hD hN f hf
    T hT S hS T₀ X Y hY0 hTN hYT σ hσ block j hNx hj hj4 box hbox hI r
  refine ⟨i, hi, hsel, hM, ?_⟩
  exact (norm_le_norm_sub_add _
    (actualTypeIJointHBPoisson A e N hN1 f S σ block j box i hM r X Y)).trans
      (add_le_add hb le_rfl)

theorem actualTypeIPairCarrierRow_jointPoisson_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (T₀ X Y : ℕ) (hY0 : 0 < Y) (hTN : (T₀ : ℝ) ≤ 40 * N)
    (hYT : Y ≤ A.primeForm (e (.inl 0)) T₀)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) T₀)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ∃ hM : 2 ≤ 2 ^ box i,
        ‖actualTypeIPairCarrierRow A e N hN1 f P (Icc 1 Y)
            (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
            σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) -
          actualTypeIJointHBPoisson A e N hN1 f P σ block j box i hM r X Y‖ ≤
          N ^ (1 - typeISmoothingExponent / 2) := by
  intro hN1
  obtain ⟨i, hi, hsel, hM, hb⟩ := actualUnitHBBoxOnPairs_jointPoisson_M0 A e hD hN f hf
    T hT P hP T₀ X Y hY0 hTN hYT σ hσ block j hNx hj hj4 box hbox hI r
  refine ⟨i, hi, hsel, hM, ?_⟩
  rwa [actualUnitHBBoxOnPairs_eq_pairCarrierRow A e N hN1 f P σ block j box X Y
    (hb_typeI_at_one_zero_M0 hN hσ hNx box hI)] at hb

end
end Erdos287.ClassicalDI.TypeI
