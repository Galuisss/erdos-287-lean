import Erdos287.ClassicalDI.Dispersion.GammaFactored.Convolution
import Erdos287.ClassicalDI.Dispersion.GammaGeometry

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem sum_indicator_subset {ι : Type*} [DecidableEq ι] (S T : Finset ι) (hT : T ⊆ S) (F : ι → ℂ) :
    (∑ a ∈ S, if a ∈ T then F a else 0) = ∑ a ∈ T, F a := by
  calc
    _ = ∑ a ∈ T, if a ∈ T then F a else 0 := by
      symm
      apply sum_subset hT
      intro a ha hnot
      exact ite_eq_right hnot
    _ = _ := sum_congr rfl (fun a ha => ite_eq_left ha)

theorem gammaDyadicUnitHBBox_eq_coprimeFactoredRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y B : ℕ)
    (hB : ∀ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock, q ≤ B)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) 1 = 0) :
    gammaDyadicUnitHBBox A e N hN (f * g) σ₀ auxBlock mainBlock block j box X Y =
      coprimeFactoredRow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
        (dyadicSlice (largeGammaCarrier N) mainBlock ×ˢ
          dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
            (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
        (Icc 1 B) (Icc 1 B) (Icc 1 Y)
        (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v : ℂ))
        σ₀ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  classical
  have hpos (q : ℕ) (hq : q ∈ dyadicSlice (largeGammaCarrier N) mainBlock) : 0 < q :=
    (largeGammaCarrier_bounds (Threshold.pos_of_quarter_le hN) (mem_filter.mp hq).1).1
  rw [gammaDyadicUnitHBBox_convolution_coprime,
    productPairDomain_eq_rectangle hpos hB, sum_filter, sum_product]
  unfold coprimeFactoredRow
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  simp_rw [actualTypeILabelRow_eq_split_kernel A e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f s _ r σ₀ block j box X Y hzero]
  by_cases hp : r * s ∈ dyadicSlice (largeGammaCarrier N) mainBlock
  · simp only [hp, ite_true, mem_product, true_and]
    by_cases hc : r.Coprime s
    · rw [if_pos hc, if_pos hc, one_mul]
      rw [sum_indicator_subset _ _ (show dyadicSlice
        (retainedLabelCarrier (SieveModel.markedCoefficients e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock ⊆
        retainedLabelCarrier (SieveModel.markedCoefficients e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support from filter_subset _ _), ← mul_sum]
      ring
    · simp only [hc, ite_false, zero_mul]
  · simp only [hp, ite_false, mem_product, false_and, sum_const_zero, mul_zero]

theorem gamma_main_carrier_le_mobius_level {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (mainBlock : ℕ) : ∀ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock, q ≤ ⌊N ^ (3 / 5 : ℝ)⌋₊ := by
  intro q hq
  apply Nat.le_floor
  exact (largeGammaCarrier_bounds (Threshold.pos_of_quarter_le hN) (mem_filter.mp hq).1).2.trans
    (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
      (by norm_num [bs, δ]))

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
