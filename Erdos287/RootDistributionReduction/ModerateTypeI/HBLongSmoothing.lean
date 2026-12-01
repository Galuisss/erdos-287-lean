import Erdos287.RootDistributionReduction.ModerateTypeI.LongInterval

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem hb_short_interval_l1_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension)
    (T Y b U j : ℕ) (hTN : (T : ℝ) ≤ 10 * N) (hYT : Y ≤ A.primeForm i T)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length (A.primeForm i T))
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    ∑ v ∈ Icc 1 (Y / 2 ^ b), ‖(hbBoxRight U j box selection v : ℂ)‖ ≤
      ((Y : ℝ) / (2 ^ b : ℕ)) * N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hY : (Y : ℝ) ≤ N ^ (3 : ℕ) := by
    apply (show (Y : ℝ) ≤ A.primeForm i T by exact_mod_cast hYT).trans
    apply (primeForm_endpoint_bounds_M26 A hD hN i hTN).trans
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 + 1 / (10 : ℝ) ^ 18) ≤ 3)
  have hB : 0 < A.primeForm i T := lt_of_le_of_lt (Nat.zero_le T) (primeForm_gt_variable A i T)
  calc
    _ ≤ ∑ _v ∈ Icc 1 (Y / 2 ^ b), N ^ (2 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro v hv
      exact hb_right_plain_uniform_M26 A hD hN i hB hTN le_rfl U j hj hj4 box hbox selection v
        (by have hh := mem_Icc.mp hv; omega)
        ((show (v : ℝ) ≤ Y by exact_mod_cast ((mem_Icc.mp hv).2.trans (Nat.div_le_self _ _))).trans hY)
    _ = (Y / 2 ^ b : ℕ) * N ^ (2 / (10 : ℝ) ^ 18) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)

/-- The original Type I HB box is smoothed inside its exact sharp product window;
the two boundary strips cost their length times the full actual centered product mass. -/
theorem gammaUnitHBBoxOnPairs_longSmoothing_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T X Y : ℕ) (hTN : (T : ℝ) ≤ 10 * N) (hYT : Y ≤ A.primeForm (e (.inl 0)) T)
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) T)) (hI : hbBoxTypeI σ block j box)
    (r : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ‖gammaUnitHBBoxOnPairs A e N hN f S σ block j box X Y -
        actualTypeILongSmooth A e N hN f S r w (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
          (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
          (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (typeILongLower X block (box i)) (typeILongUpper Y block (box i))‖ ≤
        N ^ (7 / (10 : ℝ) ^ 18) * (2 * w + 2) * ((Y : ℝ) / (2 ^ box i : ℕ)) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) T by exact_mod_cast hYT).trans
      (primeForm_endpoint_bounds_M26 A hD hN _ hTN)
  obtain ⟨i, hi, hsel, he⟩ := gammaUnitHBBoxOnPairs_eq_longSharp A e N hN f S σ block j hj box hI X Y
  refine ⟨i, hi, hsel, ?_⟩
  rw [he]
  have hH : 10 ^ 18 + 6 + 1 ≤ sieveDimension :=
    (by norm_num [rootControlExponent] : 10 ^ 18 + 6 + 1 ≤ 2 * rootControlExponent).trans rootControlExponent_bound
  have hβ := hb_short_interval_l1_M26 A hD hN (e (.inl 0)) T Y (box i)
    (dyadicHBCutoff block) j hTN hYT hj hj4 box hbox (hbBoxOuterSelection σ block j box)
  have hα : ∀ v ∈ Icc 1 (Y / 2 ^ box i), ∀ u ∈ Icc 1 Y,
      typeILongLower X block (box i) v < u → u ≤ typeILongUpper Y block (box i) v →
      ‖(if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)‖ ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    intro v hv u hu hL hR
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
      have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by have hh := mem_Icc.mp hu; omega)
      have hlog := Real.log_le_log hu0 (show (u : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hu).2)
      have hbound := typeI_log_interval_budget_M26 hN Y hY
      linarith only [hlog, hbound, Real.log_natCast_nonneg Y]
    · rw [norm_one]
      exact Real.one_le_rpow hN1 (by positivity)
  have hb := actualTypeILongSmoothing_error_M26 A e hD hN f hf hH (by norm_num) S hS r hw
    (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
    (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
    (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    (typeILongLower X block (box i)) (typeILongUpper Y block (box i))
    (N ^ (1 / (10 : ℝ) ^ 18)) (by positivity) hα T hTN (by
      intro v hv u hu hL hR
      have hv0 : 0 < v := by have hh := mem_Icc.mp hv; omega
      have hprod := (typeILong_interval_iff X Y block (box i) u v hv0 (mem_Icc.mp hu).2).mp ⟨hL, hR⟩
      have hh := mem_Ioc.mp (mem_filter.mp hprod.1).1
      exact ⟨by omega, hh.2.trans hYT⟩)
  apply hb.trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) * (2 * w + 2) *
        (((Y : ℝ) / (2 ^ box i : ℕ)) * N ^ (2 / (10 : ℝ) ^ 18)) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    _ = _ := by
      rw [show N ^ (7 / (10 : ℝ) ^ 18) =
        (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18)) * N ^ (2 / (10 : ℝ) ^ 18) by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring]
      ring

end

end Erdos287.PairPrimeMoment
