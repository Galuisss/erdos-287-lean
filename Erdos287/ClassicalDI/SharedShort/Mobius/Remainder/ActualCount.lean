import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.BoxCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.ShortGcd.WeightedNonzeroCount

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
attribute [local irreducible] Dispersion.actualDensityLabels retainedAuxiliaryRoots
  Dispersion.actualDensityModulus Dispersion.actualDensityResidue SharedShort.actualPairCarrierRootWeight
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualShared_weighted_TT_nonzero_box_count (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (κ : (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (mask : Dispersion.ActualDensityRoot A e N S T short → Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v) (U : ℕ)
    (hU : ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN f i ≠ 0 → SharedShort.actualPairCarrierRootWeight P hN f z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ U) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      sharedShortWeightedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T short)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN f) V β mask
        (fun i z => κ i.1.val z.1.val) rPhi r hM w L R h‖ ≤
      actualSharedWeightedBoxPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f κ V β ⌈5 * M⌉₊ +
      (10 * M / (U : ℝ)) * actualSharedWeightedBoxPhysicalCount
        (A := A) (e := e) (S := S) (T := T) (short := short) hN f κ V β U := by
  rw [← sharedShortWeighted_pairProduct_nonzero_family_poisson]
  have hc := typeIIShared_weighted_pairProduct_nonzero_family_count
    (ι := Dispersion.ActualDensityRoot A e N S T short) Dispersion.actualDensityModulus Dispersion.actualDensityResidue
    (SharedShort.actualPairCarrierRootWeight P hN f) V β mask (fun i z => κ i.1.val z.1.val)
    rPhi r hM hw L R U Dispersion.actualDensityResidue_coprime hU
  apply hc.trans
  apply add_le_add
  · exact (actualShared_weighted_pair_count_le_labels P hN f κ V β hV _).trans
      (actualShared_weighted_label_count_le_box hN f κ V β _)
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (Nat.cast_nonneg U))
    exact (actualShared_weighted_pair_count_le_labels P hN f κ V β hV _).trans
      (actualShared_weighted_label_count_le_box hN f κ V β _)

theorem actualShared_weighted_shared_TT_nonzero_box_count (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ) (Q : Finset ℕ)
    (κ : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s → Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v) (U : ℕ)
    (hU : ∀ s ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T s,
      SharedShort.actualPairCarrierRootWeight P hN (f s) i ≠ 0 → SharedShort.actualPairCarrierRootWeight P hN (f s) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ U) :
    ‖∑ s ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
      sharedShortWeightedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN (f s)) V β (mask s)
        (fun i z => κ s i.1.val z.1.val) rPhi r hM w L R h‖ ≤
      (∑ s ∈ Q, actualSharedWeightedBoxPhysicalCount
        (A := A) (e := e) (S := S) (T := T) (short := s) hN (f s) (κ s) V β ⌈5 * M⌉₊) +
      (10 * M / (U : ℝ)) * (∑ s ∈ Q, actualSharedWeightedBoxPhysicalCount
        (A := A) (e := e) (S := S) (T := T) (short := s) hN (f s) (κ s) V β U) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ s ∈ Q, (actualSharedWeightedBoxPhysicalCount
        (A := A) (e := e) (S := S) (T := T) (short := s) hN (f s) (κ s) V β ⌈5 * M⌉₊ +
      (10 * M / (U : ℝ)) * actualSharedWeightedBoxPhysicalCount
        (A := A) (e := e) (S := S) (T := T) (short := s) hN (f s) (κ s) V β U) := by
      exact sum_le_sum fun s hs => actualShared_weighted_TT_nonzero_box_count P hN (f s) (κ s)
        (mask s) rPhi r hM hw L R V β hV U (hU s hs)
    _ = _ := by rw [sum_add_distrib, mul_sum]
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
