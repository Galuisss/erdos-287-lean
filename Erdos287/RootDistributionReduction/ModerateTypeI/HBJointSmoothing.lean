import Erdos287.RootDistributionReduction.ModerateTypeI.JointSmoothing
import Erdos287.RootDistributionReduction.ModerateTypeI.JointWidthBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.PowerWidth

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem typeI_joint_sharp_nat_eq (X Y block b u v : ℕ) (hv : 0 < v) (huY : u ≤ Y) :
    typeIRealSharp (2 ^ b - 1 : ℕ) (2 ^ (b + 1) - 1 : ℕ) u *
      typeIRealSharp (hbWindowLower X block) (hbWindowUpper Y block) ((u : ℝ) * v) =
        if typeILongLower X block b v < u ∧ u ≤ typeILongUpper Y block b v then (1 : ℝ) else 0 := by
  classical
  have hm : 0 < (2 : ℕ) ^ b := by positivity
  have hm' : 0 < (2 : ℕ) ^ (b + 1) := by positivity
  have hlong : (2 ^ b - 1 < u ∧ u ≤ 2 ^ (b + 1) - 1) ↔ u ∈ Ico (2 ^ b) (2 ^ (b + 1)) := by
    simp only [mem_Ico]
    omega
  have hprod : (hbWindowLower X block < u * v ∧ u * v ≤ hbWindowUpper Y block) ↔
      u * v ∈ dyadicSlice (Ioc X Y) block := (mem_hbWindow_iff X Y block (u * v)).symm
  simp only [typeIRealSharp, ← Nat.cast_mul, Nat.cast_lt, Nat.cast_le, hlong, hprod,
    typeILong_interval_iff X Y block b u v hv huY]
  by_cases hp : u * v ∈ dyadicSlice (Ioc X Y) block <;>
    by_cases hl : u ∈ Ico (2 ^ b) (2 ^ (b + 1)) <;> simp only [hp, hl, ite_true, ite_false,
      and_self, and_false, false_and, mul_one, mul_zero, one_mul, zero_mul]

attribute [local irreducible] sieveDimension M26

theorem actualGammaUnitHBBoxOnPairs_jointSmoothing_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (X Y : ℕ) (hY0 : 0 < Y) (hRN : (R : ℝ) ≤ 10 * N) (hYR : Y ≤ A.primeForm (e (.inl 0)) R)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ‖gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y -
        actualTypeIJointSmooth A e N hN (gammaLargeCoefficient A e N hN L R) S r
          (typeILongWidth N (2 ^ box i)) ((Y : ℝ) * N ^ (-typeISmoothingExponent))
          (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
          (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
          (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block)‖ ≤
        N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hYR).trans
      (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact hY.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hB : 0 < A.primeForm (e (.inl 0)) R :=
    lt_of_le_of_lt (Nat.zero_le R) (primeForm_gt_variable A (e (.inl 0)) R)
  obtain ⟨i, hi, hsel, he⟩ := gammaUnitHBBoxOnPairs_eq_longSharp A e N hN
    (gammaLargeCoefficient A e N hN L R) S σ block j hj box hI X Y
  refine ⟨i, hi, hsel, ?_⟩
  have hscale := hb_typeI_selected_scale_lower hN1 hNx hσ box hI i hsel
  have hwM := typeILongWidth_pos hN0 (Nat.two_pow_pos (box i))
  have hwX : 0 < (Y : ℝ) * N ^ (-typeISmoothingExponent) :=
    mul_pos (by exact_mod_cast hY0) (Real.rpow_pos_of_pos hN0 _)
  have he' : actualTypeILongSharp A e N hN (gammaLargeCoefficient A e N hN L R) S
      (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
      (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
      (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (typeILongLower X block (box i)) (typeILongUpper Y block (box i)) =
    actualTypeIJointSharp A e N hN (gammaLargeCoefficient A e N hN L R) S
      (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
      (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
      (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block) := by
    unfold actualTypeILongSharp actualTypeIJointSharp
    apply sum_congr rfl
    intro v hv
    congr 1
    apply sum_congr rfl
    intro u hu
    have hr := typeI_joint_sharp_nat_eq X Y block (box i) u v
      (by have hh := mem_Icc.mp hv; omega) (mem_Icc.mp hu).2
    rw [hr]
    split_ifs <;> rfl
  rw [he, he']
  have hH : 10 ^ 18 + 6 + 1 ≤ sieveDimension :=
    (by norm_num [rootControlExponent] : 10 ^ 18 + 6 + 1 ≤ 2 * rootControlExponent).trans rootControlExponent_bound
  have hb := actualTypeIJointSmoothing_error_M26 A e hD hN (gammaLargeCoefficient A e N hN L R)
    (gammaLargeCoefficient_divisor_bound A e N hN L R) hH (by norm_num) S hS r hwM hwX
    (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
    (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
    (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block)
    (N ^ (1 / (10 : ℝ) ^ 18)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun v hv ↦ (mem_Icc.mp hv).1) (by
      intro v hv u hu h₁ h₂ h₃ h₄
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
        have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by have hh := mem_Icc.mp hu; omega)
        have hl := Real.log_le_log hu0 (show (u : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hu).2)
        have hb := typeI_log_interval_budget_M26 hN Y hY
        linarith only [hl, hb, Real.log_natCast_nonneg Y]
      · rw [norm_one]
        exact Real.one_le_rpow hN1 (by positivity)) R hRN
    ((show (hbWindowUpper Y block : ℝ) ≤ Y by exact_mod_cast min_le_left Y (2 ^ (block + 1) - 1)).trans
      (by exact_mod_cast hYR))
  apply hb.trans
  have hβ (v : ℕ) (hv : v ∈ Icc 1 (Y / 2 ^ box i)) :
      ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) :=
    hb_right_plain_uniform_M26 A hD hN _ hB hRN le_rfl _ j hj hj4 box hbox _ v
      (by have hh := mem_Icc.mp hv; omega)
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
    _ ≤ _ := typeI_joint_strip_budget_M26 hN hscale hY

end

end Erdos287.PairPrimeMoment
