import Erdos287.ClassicalDI.SharedShort.Deletion.Labels
import Erdos287.ClassicalDI.SharedShort.Deletion.Coefficients
import Erdos287.RootDistributionReduction.TypeIISupport

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem region_short_pos {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) : 0 < z.2.1 :=
  R.sMin_pos.trans_le (mem_Icc.mp (mem_filter.mp (R.column_mem hz false).2.1).1).1

 theorem region_scaled_column_product_pos {ι : Type*} (R : Generic.Region ι) {z : Generic.Index}
    (hz : z ∈ R.domain) (B : ℕ) (hdiv : B ∣ z.1) (col : Bool) :
    1 ≤ (z.1 / B) * z.column col := by
  have hu : 0 < z.1 / B := by
    have heq := Nat.mul_div_cancel' hdiv
    by_contra hh
    have hzero := Nat.eq_zero_of_not_pos hh
    rw [hzero, mul_zero] at heq
    exact (region_column_pos R hz false).1.ne' heq.symm
  exact Nat.mul_pos hu (region_column_pos R hz col).2



section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj

theorem actualTypeIIRegion_column_coefficient_support (f : ArithmeticFunction ℂ) {z : Generic.Index}
    (hz : z ∈ (R).domain) (col : Bool) (u v aux r : ℕ)
    (houter : z.1 = A.primeSlopes (e (.inl 1)) * u) (hcolumn : z.column col = v)
    (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A SieveModel.preCutoff e
      (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f z.2.1 u v aux r ≠ 0) :
    (aux ∣ (R).labelValue z (col, false) ∧ Squarefree aux) ∧
      (r ∣ (R).labelValue z (col, true) ∧ Squarefree r) := by
  have hsupport := rootColumnCoefficient_support A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f z.2.1 u v aux r hc
  obtain ⟨p, hp⟩ := hsupport.1
  have hpair := mem_filter.mp hp
  have hS := mem_product.mp hpair.1
  have hlabels := actualTypeIIRegion_class_labels A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    z col r z.2.1 u v houter rfl hcolumn p.1 p.2 hS.1 hS.2
    (Nat.pos_of_ne_zero hsupport.2.1.ne_zero) (region_short_pos (R) hz) hm hsupport.2.1
    hpair.2.2.1 hpair.2.2.2
  rw [hpair.2.1] at hlabels
  exact hlabels

theorem actualTypeIIRegion_scaled_label_support (f : ArithmeticFunction ℂ) {z : Generic.Index}
    (hz : z ∈ (R).domain) (d : LabelRole → ℕ)
    (hc : scaledRootPairLabelCoefficient A SieveModel.preCutoff e
      (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f z d ≠ 0) :
    d ∈ squarefreeLabelTuples ((R).labelValue z) := by
  have hsupport := scaledRootPairLabelCoefficient_support A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f z d hc
  have hcol := rootPairLabelCoefficient_support A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f _ _ _ _ d hsupport.2
  have houter : z.1 = A.primeSlopes (e (.inl 1)) * (z.1 / A.primeSlopes (e (.inl 1))) :=
    (Nat.mul_div_cancel' hsupport.1).symm
  have h₁ := actualTypeIIRegion_column_coefficient_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hz false
    _ _ (d (false, false)) (d (false, true)) houter rfl
    (region_scaled_column_product_pos (R) hz _ hsupport.1 false) hcol.1
  have h₂ := actualTypeIIRegion_column_coefficient_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hz true
    _ _ (d (true, false)) (d (true, true)) houter rfl
    (region_scaled_column_product_pos (R) hz _ hsupport.1 true) hcol.2
  have heq : twoColumnLabels (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) = d := by
    funext ⟨col, quo⟩
    cases col <;> cases quo <;> rfl
  rw [← heq]
  exact twoColumnLabels_mem (R) hz _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2

/-- The actual finite CRT coefficient sum extends exactly to the full B5
squarefree polynomial/quotient divisor-label domain. -/
theorem actualTypeIIRegion_sum_squarefree_labels (f : ArithmeticFunction ℂ) (X : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ X) {z : Generic.Index} (hz : z ∈ (R).domain) :
    (∑ d ∈ pairLabelCarrier
      (retainedLabelCarrier (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)).support) (Icc 1 ⌊X⌋₊),
      scaledRootPairLabelCoefficient A SieveModel.preCutoff e
        (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f z d) =
      ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
        scaledRootPairLabelCoefficient A SieveModel.preCutoff e
          (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f z d := by
  apply finite_sum_eq_of_support
  · intro d hd
    exact scaledRootPairLabelCoefficient_mem_carrier A _ e _ f X hf z d hd
  · intro d hd
    exact actualTypeIIRegion_scaled_label_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hz d hd

end


end
end Erdos287.ClassicalDI.SharedShort.Deletion
