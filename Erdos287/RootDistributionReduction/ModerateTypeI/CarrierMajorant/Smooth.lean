import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Squares

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualAuxUnitShortRow_beyondBV_double_smooth_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN)
    (f g : ArithmeticFunction ℂ) (S U T V : Finset ℕ)
    (hT : ∀ r ∈ T, (r : ℝ) ≤ N ^ (3 : ℕ)) (β : ℕ → ℕ → ℂ) (w : ℕ → ℝ)
    {C M K : ℝ} (hC : 0 < C) (hM : 0 < M) (hK : 0 ≤ K)
    (hS : ∀ s ∈ S, 1 ≤ (s : ℝ) / C ∧ (s : ℝ) / C ≤ 4)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4)
    (hw0 : ∀ u ∈ U, 0 ≤ w u)
    (hw : ∀ s ∈ S, ∀ u ∈ U, w u * ‖squarefreeArithmeticFactor g s‖ ^ 2 ≤ K) :
    (∑ s ∈ S, ∑ u ∈ U, (w u * ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      ‖actualAuxUnitShortRow A e N hN
        (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
        {aux} T V (β u) s u‖ ^ 2) ≤
      K * ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
        ∑ s ∈ Icc 0 ⌈5 * C⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / C) *
          smoothRowSquare M (fun u ↦
            actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u) := by
  have hs0 (s : ℕ) (hs : s ∈ S) : 0 < s := by
    have hb : C ≤ s := by simpa only [one_mul] using (le_div_iff₀ hC).mp (hS s hs).1
    exact_mod_cast hC.trans_le hb
  apply (actualAuxUnitShortRow_beyondBV_squares_M26 A e hN auxBlock mainBlock aux haux hgood
    f g S U T V hs0 hT β w hw0).trans
  calc
    _ ≤ ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
        (K * ∑ s ∈ Icc 0 ⌈5 * C⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / C) *
          smoothRowSquare M (fun u ↦ actualAuxUnitShortRow A e N hN
            (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u)) := by
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left
        (double_rows_smooth_majorant S U (fun s u ↦ w u * ‖squarefreeArithmeticFactor g s‖ ^ 2)
          (fun s u ↦ actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u)
          hC hM hK hS hU hw) (carrierFourierWeight_nonneg N m)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      ring

end

end Erdos287.PairPrimeMoment
