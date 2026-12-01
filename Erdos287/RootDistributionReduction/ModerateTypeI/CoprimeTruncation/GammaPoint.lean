import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.PointConvolution

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26

theorem gammaBeyondBVPair_good_eq_interval_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) :
    (((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
      (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)).filter
      (fun p ↦ p.2 ∈ combinedBVAuxiliaryLabels A e N hN)) =
      (gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock).filter (fun p ↦ Squarefree p.1) := by
  classical
  ext p
  rcases p with ⟨q, aux⟩
  constructor
  · intro hp
    have hh := mem_filter.mp hp
    have ha := (mem_product.mp (mem_filter.mp hh.1).1).2
    have he := gammaBeyondBVIntervalPairCarrier_main A e hN auxBlock mainBlock aux q ha hh.2
    exact mem_filter.mpr (he.mp ((mem_unitPairMainFibre _ aux q).mpr hh.1))
  · intro hp
    have hh := mem_filter.mp hp
    have ha := (mem_gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock q aux).mp hh.1
    have he := gammaBeyondBVIntervalPairCarrier_main A e hN auxBlock mainBlock aux q ha.2.1 ha.2.2
    exact mem_filter.mpr ⟨(mem_unitPairMainFibre _ aux q).mp (he.mpr hh), ha.2.2⟩

theorem actualUnitPointOnPairs_filter_aux_good {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.2 ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (m : ℕ) :
    actualUnitPointOnPairs A e N hN f P m =
      actualUnitPointOnPairs A e N hN f (P.filter (fun p ↦ p.2 ∈ combinedBVAuxiliaryLabels A e N hN)) m := by
  classical
  unfold actualUnitPointOnPairs
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hn
  have hb : p.2 ∉ combinedBVAuxiliaryLabels A e N hN := fun h ↦ hn (mem_filter.mpr ⟨hp, h⟩)
  have hg : ¬actualPoissonLabelGood A e N 1 p.2 p.1 := fun h ↦ hb (mem_filter.mpr ⟨hP p hp, h.1, h.2.1⟩)
  exact dite_eq_right hg

theorem actualUnitPointOnPairs_filter_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (m : ℕ) :
    actualUnitPointOnPairs A e N hN f P m =
      actualUnitPointOnPairs A e N hN f (P.filter (fun p ↦ Squarefree p.1)) m := by
  classical
  unfold actualUnitPointOnPairs
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hn
  have hb : ¬Squarefree p.1 := fun h ↦ hn (mem_filter.mpr ⟨hp, h⟩)
  rw [actualUnitLabelShortRow_eq_point_kernel, squarefreeArithmeticFactor_apply, ite_eq_right hb, zero_mul]

theorem actualGammaBeyondBVPoint_eq_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R auxBlock mainBlock m : ℕ) :
    actualUnitPointOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
      ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) m =
      actualUnitPointOnPairs A e N hN (actualRhoTwoStageCoefficient A e N hN L R)
        (gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) m := by
  classical
  rw [actualUnitPointOnPairs_filter_aux_good A e N hN _ _ (by
    intro p hp
    exact (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).1)]
  trans actualUnitPointOnPairs A e N hN (actualRhoTwoStageCoefficient A e N hN L R)
    (((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
      (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)).filter
      (fun p ↦ p.2 ∈ combinedBVAuxiliaryLabels A e N hN)) m
  · apply sum_congr rfl
    intro p hp
    have hq : p.1 ∈ gammaTypeICarrier N :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
    have hs := (gammaTypeICarrier_bounds (pos_of_M26_quarter_le hN) hq).2.2.2
    rw [actualUnitLabelShortRow_eq_point_kernel, actualUnitLabelShortRow_eq_point_kernel,
      squarefreeArithmeticFactor_apply, squarefreeArithmeticFactor_apply, ite_eq_left hs,
      gammaLargeCoefficient_apply, ite_eq_left (mem_filter.mp hq).2.1, ite_eq_left hs]
  · rw [gammaBeyondBVPair_good_eq_interval_squarefree]
    exact (actualUnitPointOnPairs_filter_squarefree A e N hN _ _ m).symm

theorem unitPairPointKernel_weighted_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.2 ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (w : ℕ → ℂ) (m : ℕ) :
    (∑ q ∈ P.image Prod.fst, w q * unitPairPointKernel A e N hN P m q) =
      ∑ p ∈ P, w p.1 * unitRootPointKernel A e N hN p.1 p.2 m := by
  classical
  let T := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support
  have he : ((P.image Prod.fst) ×ˢ T).filter (fun p ↦ p ∈ P) = P := by
    ext p
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨p, h, rfl⟩, hP p h⟩, h⟩⟩
  calc
    _ = ∑ q ∈ P.image Prod.fst, ∑ aux ∈ T,
        if (q, aux) ∈ P then w q * unitRootPointKernel A e N hN q aux m else 0 := by
      simp only [unitPairPointKernel, mul_sum, mul_ite, mul_zero, T]
    _ = ∑ p ∈ ((P.image Prod.fst) ×ˢ T).filter (fun p ↦ p ∈ P),
        w p.1 * unitRootPointKernel A e N hN p.1 p.2 m := by rw [sum_filter, sum_product]
    _ = _ := by rw [he]

theorem actualUnitPointOnPairs_eq_squarefree_weighted_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.2 ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (m : ℕ) :
    actualUnitPointOnPairs A e N hN f P m =
      weightedRemainder ((P.image Prod.fst).filter Squarefree) (unitPairPointKernel A e N hN P m) f := by
  classical
  trans ∑ q ∈ P.image Prod.fst, squarefreeArithmeticFactor f q * unitPairPointKernel A e N hN P m q
  · rw [unitPairPointKernel_weighted_sum A e N hN P hP]
    apply sum_congr rfl
    intro p hp
    simpa only [mul_one] using actualUnitLabelShortRow_eq_point_kernel A e N hN f 1 p.2 p.1 m
  · unfold weightedRemainder
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    change (if Squarefree q then f q else 0) * _ = _
    split_ifs <;> simp only [zero_mul]

end

end Erdos287.PairPrimeMoment
