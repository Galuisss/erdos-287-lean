import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.GammaCarrier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem actualAuxBeyondBVRow_eq_coprime_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ)
    (ha : aux ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hg : aux ∈ combinedBVAuxiliaryLabels A e N hN) (f g : ArithmeticFunction ℂ)
    (s u : ℕ) (T V : Finset ℕ) (β : ℕ → ℂ) :
    squarefreeArithmeticFactor g s * actualAuxUnitShortRow A e N hN
      (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s) {aux} T V β s u =
      ∑ r ∈ T, if (r * s, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock then
        (if r.Coprime s then (1 : ℂ) else 0) *
          (squarefreeArithmeticFactor g s * actualUnitLabelShortRow A e N hN f s aux r V β u) else 0 := by
  classical
  by_cases hs : Squarefree s
  · rw [gammaBeyondBVPair_main_fibre_eq A e hN auxBlock mainBlock aux ha hg,
      actualAuxUnitShortRow_interval A e N hN f s aux _ _ hs T V β u, mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [actualUnitLabelShortRow_coprime_factor]
    have he : (r * s, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock ↔
        gammaBeyondBVLower A e N aux mainBlock < r * s ∧ r * s ≤ gammaMainUpper N mainBlock := by
      rw [mem_gammaBeyondBVIntervalPairCarrier, mem_Ioc]
      tauto
    by_cases hi : gammaBeyondBVLower A e N aux mainBlock < r * s ∧ r * s ≤ gammaMainUpper N mainBlock
    · rw [ite_eq_left hi, ite_eq_left (he.mpr hi)]
      by_cases hc : r.Coprime s
      · rw [ite_eq_left hc, ite_eq_left hc, one_mul]
      · rw [ite_eq_right hc, ite_eq_right hc, zero_mul, mul_zero]
    · rw [ite_eq_right hi, ite_eq_right (fun hh ↦ hi (he.mp hh)), mul_zero]
  · have hz : squarefreeArithmeticFactor g s = 0 := ite_eq_right hs
    rw [hz, zero_mul]
    apply Eq.symm
    apply sum_eq_zero
    intro r hr
    split_ifs <;> simp only [zero_mul, mul_zero]

theorem actualUnitLabelShortRow_product_singleton {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r u v : ℕ) :
    actualUnitLabelShortRow A e N hN f s aux r {v} (fun _ ↦ 1) u =
      actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) (u * v) := by
  classical
  unfold actualUnitLabelShortRow
  by_cases h : actualPoissonLabelGood A e N s aux r
  · simp only [dite_eq_left h, unitRootShortRow, unitShortColumn, sum_singleton, one_mul, typeIResidueTest_product]
  · simp only [dite_eq_right h]

theorem actualUnitLabelShortRow_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r u : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualUnitLabelShortRow A e N hN f s aux r V β u =
      ∑ v ∈ V, β v * actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) (u * v) := by
  rw [actualUnitLabelShortRow_eq_sum]
  apply sum_congr rfl
  intro v hv
  rw [actualUnitLabelShortRow_product_singleton A e N hN f s aux r u v]

end

end Erdos287.PairPrimeMoment
