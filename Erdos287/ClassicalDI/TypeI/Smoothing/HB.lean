import Erdos287.ClassicalDI.TypeI.Smoothing.Box
import Erdos287.RootDistributionReduction.ModerateTypeI.JointWidthBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.PowerWidth

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  actualUnitHBBoxOnPairs actualTypeIJointSharp actualTypeIJointSmooth actualUnitPointOnPairs

theorem hb_typeI_at_one_zero_M0 {N σ : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hσ : 1 / 4 ≤ σ) {block j : ℕ} (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) :
    hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0 := by
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hsmall : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN)
      (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  have htwo : (2 : ℝ) ≤ N ^ (1 / 4 : ℝ) := hsmall.trans
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  obtain ⟨i, hsel, hi, hscale⟩ := hb_typeI_outer_selection box hI
  have hM : 2 ≤ (2 : ℕ) ^ box i := by
    exact_mod_cast htwo.trans (hb_typeI_selected_scale_lower hN1.le hNx hσ box hI i hsel)
  by_contra hn
  rw [hsel, hb_singleton_left_factor] at hn
  have hlo := (dyadicArithmeticFactor_nezero_bounds _ (box i) 1 hn).1
  omega

theorem actualUnitHBBoxOnPairs_eq_pairCarrierRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0) :
    actualUnitHBBoxOnPairs A e N hN f P σ block j box X Y =
      actualTypeIPairCarrierRow A e N hN f P (Icc 1 Y)
        (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
        σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  unfold actualUnitHBBoxOnPairs actualTypeIPairCarrierRow
  exact sum_congr rfl (fun p hp => actualUnitRootHBBox_eq_row A e N hN f p.1 p.2
    σ block j box X Y hzero)

theorem actualUnitHBBoxOnPairs_eq_typeIRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (T : Finset ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0) :
    actualUnitHBBoxOnPairs A e N hN f
      (T ×ˢ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) σ block j box X Y =
      actualTypeIRow A e N hN f T (Icc 1 Y)
        (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
        σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  unfold actualUnitHBBoxOnPairs actualTypeIRow actualTypeIShortRow
  simp only [sum_product]
  simp_rw [actualUnitRootHBBox_eq_row A e N hN f _ _ σ block j box X Y hzero]
  exact sum_comm

theorem actualUnitHBBoxOnPairs_jointSmoothing_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
      ‖actualUnitHBBoxOnPairs A e N hN1 f S σ block j box X Y -
        actualTypeIJointSmooth A e N hN1 f S r
          (typeILongWidth N (2 ^ box i)) ((Y : ℝ) * N ^ (-typeISmoothingExponent))
          (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
          (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block)‖ ≤
        N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  have hBpow := Dispersion.primeForm_endpoint_bounds A hD hN (e (.inl 0)) hTN
  have hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) T₀ by exact_mod_cast hYT).trans hBpow
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact hY.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  have hB : 0 < A.primeForm (e (.inl 0)) T₀ :=
    lt_of_le_of_lt (Nat.zero_le T₀) (primeForm_gt_variable A _ _)
  obtain ⟨i, hi, hsel, he⟩ := actualUnitHBBoxOnPairs_eq_jointSharp A e N hN1 f S σ block j hj box hI X Y
  refine ⟨i, hi, hsel, ?_⟩
  have hscale := hb_typeI_selected_scale_lower hN1.le hNx hσ box hI i hsel
  have hwM := typeILongWidth_pos hN0 (Nat.two_pow_pos (box i))
  have hwX : 0 < (Y : ℝ) * N ^ (-typeISmoothingExponent) :=
    mul_pos (by exact_mod_cast hY0) (Real.rpow_pos_of_pos hN0 _)
  rw [he]
  have hH : 10 ^ 18 + 6 + 1 ≤ sieveDimension :=
    ((by norm_num [rootControlExponent] : 10 ^ 18 + 6 + 1 ≤ 2 * rootControlExponent).trans
      rootControlExponent_bound).trans Threshold.dimension_ge_legacy
  have hb := actualTypeIJointSmoothing_error_M0 A e hD hN f hf hH (by norm_num) T hT S hS r hwM hwX
    (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
    (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
    (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block)
    (N ^ (1 / (10 : ℝ) ^ 18)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun v hv => (mem_Icc.mp hv).1) (by
      intro v hv u hu h₁ h₂ h₃ h₄
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
        have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by have hh := mem_Icc.mp hu; omega)
        have hl := Real.log_le_log hu0 (show (u : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hu).2)
        have hb := typeI_log_interval_budget_M0 hN Y hY
        linarith only [hl, hb, Real.log_natCast_nonneg Y]
      · rw [norm_one]
        exact Real.one_le_rpow hN1.le (by positivity)) T₀ hTN
    ((show (hbWindowUpper Y block : ℝ) ≤ Y by exact_mod_cast min_le_left Y (2 ^ (block + 1) - 1)).trans
      (by exact_mod_cast hYT))
  apply hb.trans
  have hβ (v : ℕ) (hv : v ∈ Icc 1 (Y / 2 ^ box i)) :
      ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖ ≤
        N ^ (2 / (10 : ℝ) ^ 18) :=
    hb_right_plain_uniform_M0 hN hB hBpow _ j hj hj4 box hbox _ v (mem_Icc.mp hv).1
      ((show (v : ℝ) ≤ Y by exact_mod_cast ((mem_Icc.mp hv).2.trans (Nat.div_le_self _ _))).trans hY3)
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) *
        ∑ v ∈ Icc 1 (Y / 2 ^ box i), N ^ (2 / (10 : ℝ) ^ 18) *
          (2 * typeILongWidth N (2 ^ box i) + 2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) / v + 4) := by
      gcongr with v hv
      exact hβ v hv
    _ = N ^ (7 / (10 : ℝ) ^ 18) * ∑ v ∈ Icc 1 (Y / 2 ^ box i),
        (2 * typeILongWidth N (2 ^ box i) + 2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) / v + 4) := by
      rw [← mul_sum]
      rw [show N ^ (7 / (10 : ℝ) ^ 18) =
        N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring]
      ring
    _ ≤ _ := typeI_joint_strip_budget_M26 (Threshold.legacy_quarter_le hN) hscale hY

end
end Erdos287.ClassicalDI.TypeI
