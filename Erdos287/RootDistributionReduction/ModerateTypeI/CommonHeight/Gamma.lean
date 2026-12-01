import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.HB

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualGammaUnitHBBoxOnPairs_commonPoisson_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (S : Finset (ℕ × ℕ)) (mainBlock : ℕ)
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hSblock : ∀ p ∈ S, p.1 ∈ dyadicSlice (typeIWFCarrier N) mainBlock)
    (X Y : ℕ) (hY0 : 0 < Y) (hRN : (R : ℝ) ≤ 10 * N) (hYR : Y ≤ A.primeForm (e (.inl 0)) R)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (hI : hbBoxTypeI σ block j box) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ∃ hM : 2 ≤ 2 ^ box i,
        ‖gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y -
          actualTypeIJointHBCommonTruncation A e N hN (gammaLargeCoefficient A e N hN L R) S mainBlock σ block j box i hM X Y‖ ≤
          N ^ (1 - typeISmoothingExponent / 4) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  obtain ⟨i, hi, hsel, hM, hb⟩ := actualGammaUnitHBBoxOnPairs_jointPoisson_M26 A e hD hN L R S hS
    X Y hY0 hRN hYR σ hσ block j hNx hj hj4 box hbox hI DICutoff.order
  refine ⟨i, hi, hsel, hM, ?_⟩
  have ht := actualTypeIJointHBPoisson_common_tail_M26 A e hD hN (gammaLargeCoefficient A e N hN L R)
    (gammaLargeCoefficient_divisor_bound A e N hN L R) S mainBlock hS hSblock R X Y hY0 hRN hYR σ block j hj hj4 box hbox i hM
  have htail : N ^ (-92 : ℝ) ≤ N ^ (1 - typeISmoothingExponent / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])
  have htwo : (2 : ℝ) ≤ N ^ (typeISmoothingExponent / 4) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num [typeISmoothingExponent] : 1 / (10 : ℝ) ^ 18 ≤ typeISmoothingExponent / 4))
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  calc
    _ ≤ ‖gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y -
        actualTypeIJointHBPoisson A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box i hM DICutoff.order X Y‖ +
      ‖actualTypeIJointHBPoisson A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box i hM DICutoff.order X Y -
        actualTypeIJointHBCommonTruncation A e N hN (gammaLargeCoefficient A e N hN L R) S mainBlock σ block j box i hM X Y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * N ^ (1 - typeISmoothingExponent / 2) := by linarith only [hb, ht, htail]
    _ ≤ N ^ (typeISmoothingExponent / 4) * N ^ (1 - typeISmoothingExponent / 2) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
