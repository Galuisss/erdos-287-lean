import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Dyadic
import Erdos287.RootDistributionReduction.ModerateTypeI.JointHBTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualTypeIJointHBCommonTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (mainBlock : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ S, actualUnitLabelCommonTruncation A e N hN f
        (typeIJointSchwartz DICutoff.order (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := 2 ^ box i) (Nat.two_pow_pos _))
          (typeILongWidth N Y) j i.val (2 ^ box i - 1) (2 ^ (box i + 1) - 1)
          (by omega) (hbWindowLower X block) (hbWindowUpper Y block) v)
        (typeIDyadicFirstHeight A e N (2 ^ box i) p.2 mainBlock) p.2 p.1 v

theorem actualTypeIJointHBPoisson_common_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S : Finset (ℕ × ℕ)) (mainBlock : ℕ)
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hSblock : ∀ p ∈ S, p.1 ∈ dyadicSlice (typeIWFCarrier N) mainBlock)
    (T X Y : ℕ) (hY0 : 0 < Y) (hTN : (T : ℝ) ≤ 10 * N) (hYT : Y ≤ A.primeForm (e (.inl 0)) T)
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) T))
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i) :
    ‖actualTypeIJointHBPoisson A e N hN f S σ block j box i hM DICutoff.order X Y -
      actualTypeIJointHBCommonTruncation A e N hN f S mainBlock σ block j box i hM X Y‖ ≤ N ^ (-92 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have h2N : (2 : ℝ) ≤ N := by
    linarith only [log_scale_lower_M26 hN, Real.log_le_self hN0.le]
  have hB0 : 0 < A.primeForm (e (.inl 0)) T := lt_of_le_of_lt (Nat.zero_le T) (primeForm_gt_variable A _ T)
  have hBp := primeForm_endpoint_bounds_M26 A hD hN (e (.inl 0)) hTN
  have hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) T by exact_mod_cast hYT).trans hBp
  have hY2 : (Y : ℝ) ≤ N ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast N 2]
    exact hY.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact hY.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hboxi := (Fintype.mem_piFinset.mp hbox) i
  have hMB : 2 ^ box i ≤ A.primeForm (e (.inl 0)) T :=
    (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hboxi))).trans (Nat.pow_log_le_self 2 hB0.ne')
  have hlong : ((2 * (2 ^ box i) - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    apply (show ((2 * (2 ^ box i) - 1 : ℕ) : ℝ) ≤ 2 * (A.primeForm (e (.inl 0)) T : ℝ) by exact_mod_cast (by omega : 2 * (2 ^ box i) - 1 ≤ 2 * A.primeForm (e (.inl 0)) T)).trans
    calc
      _ ≤ N * N ^ (1 + 1 / (10 : ℝ) ^ 18) := mul_le_mul h2N hBp (Nat.cast_nonneg _) hN0.le
      _ = N ^ (2 + 1 / (10 : ℝ) ^ 18) := by
        calc
          _ = N ^ (1 : ℝ) * N ^ (1 + 1 / (10 : ℝ) ^ 18) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := by rw [← Real.rpow_natCast N 3]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpow : 2 * (2 ^ box i) = 2 ^ (box i + 1) := by rw [pow_succ]; ring
  have hpaircard : (S.card : ℝ) ≤ N := by
    have hqcard : ((typeIWFCarrier N).card : ℝ) ≤ N ^ (27 / 50 : ℝ) :=
      positive_nat_finset_card_le _ (by positivity) (fun q hq ↦ typeIWFCarrier_bounds hN0 hq)
    have hacard := actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN)
    calc
      _ ≤ ((typeIWFCarrier N ×ˢ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support).card : ℝ) := by exact_mod_cast card_le_card hS
      _ = ((typeIWFCarrier N).card : ℝ) * (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support).card := by simp
      _ ≤ N ^ (27 / 50 : ℝ) * N ^ (2 * sieveDelta) := mul_le_mul hqcard hacard (Nat.cast_nonneg _) (by positivity)
      _ = N ^ (27 / 50 + 2 * sieveDelta) := (Real.rpow_add hN0 _ _).symm
      _ ≤ N := (Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num [sieveDelta] : (27 / 50 + 2 * sieveDelta : ℝ) ≤ 1)).trans_eq (Real.rpow_one N)
  have hvcard : ((Icc 1 (Y / 2 ^ box i)).card : ℝ) ≤ N ^ (2 : ℕ) := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      (show ((Y / 2 ^ box i : ℕ) : ℝ) ≤ N ^ (2 : ℕ) from
        (show ((Y / 2 ^ box i : ℕ) : ℝ) ≤ Y by exact_mod_cast Nat.div_le_self Y (2 ^ box i)).trans hY2)
  have hβ (v : ℕ) (hv : v ∈ Icc 1 (Y / 2 ^ box i)) :
      ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖ ≤ N := by
    apply (hb_right_plain_uniform_M26 A hD hN _ hB0 hTN le_rfl _ j hj hj4 box hbox _ v
      (mem_Icc.mp hv).1 ((show (v : ℝ) ≤ Y by exact_mod_cast ((mem_Icc.mp hv).2.trans (Nat.div_le_self _ _))).trans hY3)).trans
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : 2 / (10 : ℝ) ^ 18 ≤ 1)).trans_eq (Real.rpow_one N)
  unfold actualTypeIJointHBPoisson actualTypeIJointHBCommonTruncation
  change ‖(∑ v ∈ Icc 1 (Y / 2 ^ box i), _) - ∑ v ∈ Icc 1 (Y / 2 ^ box i), _‖ ≤ _
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v ∈ Icc 1 (Y / 2 ^ box i), N * ((S.card : ℝ) * N ^ (-96 : ℝ)) := by
      apply sum_le_sum
      intro v hv
      rw [← mul_sub, norm_mul]
      apply mul_le_mul (hβ v hv) _ (norm_nonneg _) hN0.le
      rw [← sum_sub_distrib]
      have hconst : (S.card : ℝ) * N ^ (-96 : ℝ) = ∑ _p ∈ S, N ^ (-96 : ℝ) := by simp
      rw [hconst]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro p hp
      have hv0 := (mem_Icc.mp hv).1
      have hMv : (2 ^ box i) * v ≤ Y := by
        have hh := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (box i))).mp (mem_Icc.mp hv).2
        simpa only [mul_comm] using hh
      have ht := actualUnitLabelJointDyadicTruncation_tail_M26 A e hD hN (2 ^ box i) Y hM hY0 j i.val
        (hbWindowLower X block) (hbWindowUpper Y block) Y v hlong (min_le_left _ _) hv0 hMv f hf p.2 mainBlock p.1
        (hSblock p hp)
      have hs := typeIJointSchwartz_finite_nat_support DICutoff.order
        (typeILongWidth_pos hN0 (Nat.two_pow_pos (box i))) (typeILongWidth_pos hN0 hY0)
        j i.val (2 ^ box i - 1) (2 * (2 ^ box i) - 1) (hbWindowLower X block) (hbWindowUpper Y block) Y v
        (by omega) (min_le_left _ _) hv0
      dsimp only at ht
      rw [actualUnitLabelSchwartzPoisson_eq A e N hN f _ Y p.1 p.2 v hs] at ht
      simpa only [typeILongWidth, hpow, Nat.cast_pow, Nat.cast_ofNat] using ht
    _ = ((Icc 1 (Y / 2 ^ box i)).card : ℝ) * (N * ((S.card : ℝ) * N ^ (-96 : ℝ))) := by simp
    _ ≤ N ^ (2 : ℕ) * (N * (N * N ^ (-96 : ℝ))) := by gcongr
    _ = _ := by
      calc
        _ = N ^ (4 : ℕ) * N ^ (-96 : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_natCast N 4, ← Real.rpow_add hN0]; congr 1; norm_num

end

end Erdos287.PairPrimeMoment
