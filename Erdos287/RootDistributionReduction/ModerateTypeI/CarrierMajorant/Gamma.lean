import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Rows
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FourierBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem gammaMainUpper_lt_carrierFourierModulus_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (b : ℕ) :
    gammaMainUpper N b < carrierFourierModulus N := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hfloor : ⌊N ^ (27 / 50 : ℝ)⌋₊ ≤ ⌊N ^ (3 : ℕ)⌋₊ := by
    apply Nat.floor_mono
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hupper : gammaMainUpper N b ≤ ⌊N ^ (27 / 50 : ℝ)⌋₊ := by
    unfold gammaMainUpper
    omega
  exact hupper.trans_lt (Nat.lt_succ_of_le hfloor)

theorem actualAuxUnitShortRow_beyondBV_majorant_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN)
    (f : ArithmeticFunction ℂ) (short : ℕ) (hshort : Squarefree short) (hs : 0 < short)
    (T V : Finset ℕ) (hT : ∀ r ∈ T, (r : ℝ) ≤ N ^ (3 : ℕ)) (β : ℕ → ℂ) (u : ℕ) :
    ‖actualAuxUnitShortRow A e N hN
      (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f short)
      {aux} T V β short u‖ ^ 2 ≤
      ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
        ‖actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) short) {aux} T V β short u‖ ^ 2 := by
  classical
  rw [gammaBeyondBVPair_main_fibre_eq A e hN auxBlock mainBlock aux haux hgood]
  let L := gammaBeyondBVLower A e N aux mainBlock
  let R := gammaMainUpper N mainBlock
  by_cases hLR : L ≤ R
  · have h := actualAuxUnitShortRow_interval_majorant (q := carrierFourierModulus N) A e N hN f short aux L R
      hshort hs hLR (gammaMainUpper_lt_carrierFourierModulus_M26 hN mainBlock) T V
      (fun r hr ↦ carrierFourier_lt (hT r hr)) β u
    simpa only [carrierFourierWeight, mul_sum, mul_assoc, L, R] using h
  · rw [actualAuxUnitShortRow_interval A e N hN f short aux L R hshort T V β u]
    have hz : (∑ r ∈ T, if L < r * short ∧ r * short ≤ R then
        actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u else 0) = 0 := by
      apply sum_eq_zero
      intro r hr
      apply ite_eq_right
      omega
    rw [hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact sum_nonneg (fun m hm ↦ mul_nonneg (carrierFourierWeight_nonneg N m) (sq_nonneg _))

theorem actualAuxUnitShortRow_beyondBV_weighted_majorant_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN)
    (f g : ArithmeticFunction ℂ) (short : ℕ) (hs : 0 < short)
    (T V : Finset ℕ) (hT : ∀ r ∈ T, (r : ℝ) ≤ N ^ (3 : ℕ)) (β : ℕ → ℂ) (u : ℕ) :
    ‖squarefreeArithmeticFactor g short‖ ^ 2 *
      ‖actualAuxUnitShortRow A e N hN
        (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f short)
        {aux} T V β short u‖ ^ 2 ≤
      ‖squarefreeArithmeticFactor g short‖ ^ 2 *
        ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
          ‖actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) short) {aux} T V β short u‖ ^ 2 := by
  by_cases hshort : Squarefree short
  · exact mul_le_mul_of_nonneg_left
      (actualAuxUnitShortRow_beyondBV_majorant_M26 A e hN auxBlock mainBlock aux haux hgood f short hshort hs T V hT β u)
      (sq_nonneg _)
  · simp only [squarefreeArithmeticFactor_apply, ite_eq_right hshort, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, le_refl]

end

end Erdos287.PairPrimeMoment
