import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualFamily
import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.CountMono
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.BoxCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots actualDensityModulus actualDensityResidue actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualShared_submasked_TT_nonzero_box_count (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop)
    (maskRoot : ActualDensityRoot A e N S T short → ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (hmask : ∀ i z m v, maskRoot i z m v → mask i.1.val z.1.val m v)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v) (U : ℕ)
    (hU : ∀ i z : ActualDensityRoot A e N S T short,
      actualPairCarrierRootWeight P hN f i ≠ 0 → actualPairCarrierRootWeight P hN f z ≠ 0 →
      Nat.lcm (actualDensityModulus i) (actualDensityModulus z) ≤ U) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N S T short)
        actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
        maskRoot rPhi r hM w L R h‖ ≤
      actualSharedBoxPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f mask V β ⌈5 * M⌉₊ +
      (10 * M / (U : ℝ)) *
        actualSharedBoxPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
          hN f mask V β U := by
  rw [← typeIIShared_pairProduct_nonzero_family_poisson]
  have hcount := typeIIShared_nonzero_count_domination
    (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
    (actualPairCarrierRootWeight P hN f) V β maskRoot (fun i z m v => mask i.1.val z.1.val m v) hmask
    rPhi r hM hw L R U actualDensityResidue_coprime hU
  apply hcount.trans
  apply add_le_add
  · exact (actualShared_pair_count_family_le_labels P hN f mask V β hV _).trans
      (actualShared_label_physical_count_le_box hN f mask V β _)
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (Nat.cast_nonneg U))
    exact (actualShared_pair_count_family_le_labels P hN f mask V β hV _).trans
      (actualShared_label_physical_count_le_box hN f mask V β _)

theorem actualShared_shared_submasked_TT_nonzero_box_count (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (Q : Finset ℕ) (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop)
    (maskRoot : ∀ short, ActualDensityRoot A e N S T short → ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (hmask : ∀ short ∈ Q, ∀ i z m v, maskRoot short i z m v → mask i.1.val z.1.val m v)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v) (U : ℕ)
    (hU : ∀ short ∈ Q, ∀ i z : ActualDensityRoot A e N S T short,
      actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (actualDensityModulus i) (actualDensityModulus z) ≤ U) :
    ‖∑ short ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N S T short)
        actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f short)) V β
        (maskRoot short) rPhi r hM w L R h‖ ≤
      (∑ short ∈ Q, actualSharedBoxPhysicalCount
        (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β ⌈5 * M⌉₊) +
      (10 * M / (U : ℝ)) *
        (∑ short ∈ Q, actualSharedBoxPhysicalCount
          (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β U) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ short ∈ Q,
        (actualSharedBoxPhysicalCount
          (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β ⌈5 * M⌉₊ +
        (10 * M / (U : ℝ)) * actualSharedBoxPhysicalCount
          (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β U) := by
      apply sum_le_sum
      intro short hs
      exact actualShared_submasked_TT_nonzero_box_count P hN (f short) mask (maskRoot short) (hmask short hs)
        rPhi r hM hw L R V β hV U (hU short hs)
    _ = _ := by rw [sum_add_distrib, mul_sum]

end
end Erdos287.PairPrimeMoment
