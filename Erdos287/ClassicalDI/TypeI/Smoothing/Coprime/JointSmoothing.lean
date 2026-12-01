import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.JointBoundary
import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.HB

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.GammaFactored.unitWFCoprimePrefixPoint

theorem pointJointSmooth_eq_prefixPhysical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (σ : ℝ) (block j : ℕ) (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) :
    pointJointSmooth (Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN f g P T S K D)
      DICutoff.order (typeILongWidth N (2 ^ box i)) (typeILongWidth N Y)
      (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
      (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (2 ^ box i - 1 : ℕ) (2 * 2 ^ box i - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block) =
    prefixPhysical A e N hN f g P T S K D (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (jointHBProfile N hN box i hM X Y) Y := by
  unfold pointJointSmooth prefixPhysical
  apply sum_congr rfl
  intro v hv
  congr 1
  calc
    _ = ∑ u ∈ Icc 1 Y, jointHBProfile N hN box i hM X Y v u *
        Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN f g P T S K D (u * v) := by
      apply sum_congr rfl
      intro u hu
      rw [jointHBProfile, typeIJointSchwartz_apply]
    _ = _ := by
      apply sum_subset (by intro u hu; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hu).2⟩)
      intro u hu hnot
      have hu0 : u = 0 := by
        have hh := mem_Icc.mp hu
        have hn : ¬(1 ≤ u ∧ u ≤ Y) := by simpa only [mem_Icc] using hnot
        omega
      subst u
      have hz : jointHBProfile N hN box i hM X Y v 0 = 0 := by
        rw [jointHBProfile, typeIJointSchwartz_apply, typeIJointCutoff,
          typeILongCutoff_zero_left _
            (typeILongWidth_pos (zero_lt_one.trans hN) (Nat.two_pow_pos (box i)))
            (Nat.cast_nonneg _), zero_mul, Complex.ofReal_zero, mul_zero]
      rw [Nat.cast_zero, hz, zero_mul]

theorem actualWFCoprimePrefixHBBox_jointSmoothing_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hI : hbBoxTypeI σ block j box) (X Y : ℕ) (hY0 : 0 < Y)
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧ ∃ hM : 2 ≤ 2 ^ box i,
      ‖actualWFCoprimePrefixHBBox A e N hN1 f g P T S K D (dyadicSlice (Ioc X Y) block)
        (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) -
        prefixPhysical A e N hN1 f g P T S K D (Icc 1 (Y / 2 ^ box i))
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (jointHBProfile N hN1 box i hM X Y) Y‖ ≤ N ^ (1 - typeISmoothingExponent / 4) := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := hY.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans_eq (Real.rpow_natCast N 3))
  let F := Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN1 f g P T S K D
  obtain ⟨i, hi, hsel, he⟩ := hbTypeI_pairs_eq_jointSharp F σ block j hj box hI X Y
  have hscale := hb_typeI_selected_scale_lower hN1.le hNx hσ box hI i hsel
  have hsmall : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  have hM : 2 ≤ (2 : ℕ) ^ box i := by
    exact_mod_cast (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : 1 / (10 : ℝ) ^ 18 ≤ 1 / 4))).trans hscale
  refine ⟨i, hi, hsel, hM, ?_⟩
  have hwM := typeILongWidth_pos hN0 (Nat.two_pow_pos (box i))
  have hwX := typeILongWidth_pos hN0 hY0
  have hb := pointJointSmoothing_error F (B := N ^ (10 * DITail.omega)) (by positivity)
    DICutoff.order hwM hwX (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
    (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
    (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    (2 ^ box i - 1 : ℕ) (2 * 2 ^ box i - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block)
    (N ^ (1 / (10 : ℝ) ^ 18)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun v hv => (mem_Icc.mp hv).1) (by
      intro v hv u hu h₁ h₂ h₃ h₄
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
        have hu0 : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.mp hu).1
        have hl := Real.log_le_log hu0 (show (u : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hu).2)
        have hh := typeI_log_interval_budget_M0 hN Y hY
        linarith only [hl, hh, Real.log_natCast_nonneg Y]
      · rw [norm_one]
        exact Real.one_le_rpow hN1.le (by positivity)) (by
      intro v hv u hu h₁ h₂ h₃ h₄
      apply unitWFCoprimePrefixPoint_bound_M0 A e hD hN f g hf hg P T S K D hT hS hTS (u * v)
      · exact Nat.mul_pos (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
      · exact (show ((u * v : ℕ) : ℝ) ≤ Y by
          push_cast
          exact h₄.trans (by exact_mod_cast min_le_left Y (2 ^ (block + 1) - 1))).trans hY3)
  have hpow : (2 : ℕ) ^ (box i + 1) = 2 * 2 ^ box i := by rw [pow_succ]; ring
  unfold actualWFCoprimePrefixHBBox
  rw [he]
  change ‖pointJointSharp F _ _ _ _ _ _ _ _ - _‖ ≤ _
  rw [← pointJointSmooth_eq_prefixPhysical]
  change ‖pointJointSharp F _ _ _ _ _ _ _ _ - pointJointSmooth F _ _ _ _ _ _ _ _ _ _ _‖ ≤ _
  rw [hpow]
  apply hb.trans
  have hβ (v : ℕ) (hv : v ∈ Icc 1 (Y / 2 ^ box i)) :
      ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖ ≤
        N ^ (2 / (10 : ℝ) ^ 18) := hb_right_plain_uniform_M0 hN hB hBN _ j hj hj4 box hbox _ v
      (mem_Icc.mp hv).1 ((show (v : ℝ) ≤ Y by exact_mod_cast ((mem_Icc.mp hv).2.trans (Nat.div_le_self _ _))).trans hY3)
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (10 * DITail.omega) *
        ∑ v ∈ Icc 1 (Y / 2 ^ box i), N ^ (2 / (10 : ℝ) ^ 18) *
          (2 * typeILongWidth N (2 ^ box i) + 2 * typeILongWidth N Y / v + 4) := by
      gcongr with v hv
      exact hβ v hv
    _ = N ^ (6 * DITail.omega) * (N ^ (7 / (10 : ℝ) ^ 18) *
        ∑ v ∈ Icc 1 (Y / 2 ^ box i),
          (2 * typeILongWidth N (2 ^ box i) + 2 * typeILongWidth N Y / v + 4)) := by
      rw [← mul_sum]
      conv_rhs => rw [← mul_assoc]
      rw [show N ^ (6 * DITail.omega) * N ^ (7 / (10 : ℝ) ^ 18) =
        N ^ (1 / (10 : ℝ) ^ 18) * N ^ (10 * DITail.omega) * N ^ (2 / (10 : ℝ) ^ 18) by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num [DITail.omega]]
      ring
    _ ≤ N ^ (6 * DITail.omega) * N ^ (1 - typeISmoothingExponent / 2) :=
      mul_le_mul_of_nonneg_left (typeI_joint_strip_budget_M26 (Threshold.legacy_quarter_le hN) hscale hY) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DITail.omega, typeISmoothingExponent])

end
end Erdos287.ClassicalDI.TypeI
