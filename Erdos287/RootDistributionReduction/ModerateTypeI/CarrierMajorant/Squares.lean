import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Gamma

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem double_rows_smooth_majorant (S U : Finset ℕ) (w : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℂ)
    {C M K : ℝ} (hC : 0 < C) (hM : 0 < M) (hK : 0 ≤ K)
    (hS : ∀ s ∈ S, 1 ≤ (s : ℝ) / C ∧ (s : ℝ) / C ≤ 4)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4)
    (hw : ∀ s ∈ S, ∀ u ∈ U, w s u ≤ K) :
    (∑ s ∈ S, ∑ u ∈ U, w s u * ‖F s u‖ ^ 2) ≤
      K * ∑ s ∈ Icc 0 ⌈5 * C⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / C) * smoothRowSquare M (F s) := by
  calc
    _ = ∑ u ∈ U, ∑ s ∈ S, w s u * ‖F s u‖ ^ 2 := sum_comm
    _ ≤ ∑ u ∈ U, K * smoothRowSquare C (fun s ↦ F s u) := by
      apply sum_le_sum
      intro u hu
      exact long_rows_smooth_majorant S (fun s ↦ w s u) (fun s ↦ F s u) hC hK hS (fun s hs ↦ hw s hs u hu)
    _ = K * ∑ s ∈ Icc 0 ⌈5 * C⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / C) * ∑ u ∈ U, ‖F s u‖ ^ 2 := by
      simp only [smoothRowSquare, mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (DICutoff.phi_bounds _ _).1
      simpa only [one_mul] using
        long_rows_smooth_majorant U (fun _ ↦ (1 : ℝ)) (F s) hM (by norm_num : (0 : ℝ) ≤ 1) hU (by intros; exact le_rfl)

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualAuxUnitShortRow_beyondBV_squares_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN)
    (f g : ArithmeticFunction ℂ) (S U T V : Finset ℕ) (hS : ∀ s ∈ S, 0 < s)
    (hT : ∀ r ∈ T, (r : ℝ) ≤ N ^ (3 : ℕ)) (β : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ u ∈ U, 0 ≤ w u) :
    (∑ s ∈ S, ∑ u ∈ U, (w u * ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      ‖actualAuxUnitShortRow A e N hN
        (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
        {aux} T V (β u) s u‖ ^ 2) ≤
      ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
        ∑ s ∈ S, ∑ u ∈ U, (w u * ‖squarefreeArithmeticFactor g s‖ ^ 2) *
          ‖actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ s ∈ S, ∑ u ∈ U, w u * (‖squarefreeArithmeticFactor g s‖ ^ 2 *
        ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
          ‖actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u‖ ^ 2) := by
      apply sum_le_sum
      intro s hs
      apply sum_le_sum
      intro u hu
      have h := mul_le_mul_of_nonneg_left
        (actualAuxUnitShortRow_beyondBV_weighted_majorant_M26 A e hN auxBlock mainBlock aux haux hgood
          f g s (hS s hs) T V hT (β u) u) (hw u hu)
      simpa only [mul_assoc] using h
    _ = _ := by
      simp only [mul_sum]
      rw [sum_rotate_three]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro s hs
      apply sum_congr rfl
      intro u hu
      ring

end

end Erdos287.PairPrimeMoment
