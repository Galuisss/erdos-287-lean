import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.SourceSets
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.ZeroSupport

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots DICutoff.order
  Native.actualSharedBeyondBVKernelRow Native.actualSharedStaticPeriod Native.actualSharedLabelStaticPeriod
  naturalKernelRow
set_option maxHeartbeats 800000
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

/-- One true gcd/split node, with all original roots and the completed original short column. -/
theorem reduced_root_rows_eq_cutoff_label_boxes
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Hs : Finset ℕ) (V : ℕ) (hV : 0 < V)
    (hβ : ∀ k, k ∉ Ico V (2 * V) → β k = 0)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → Prop)
    (d : ℕ) (dL dR ell : ℕ+) (hd : 0 < d) (sign : ℤ) (rPhi r : ℕ) (M : ℝ)
    (U : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1,
      ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
        if labelGate mask ell i.1.val z.1.val then
          ∑ m ∈ sharedCommonReducedCarrier (Ico V (2 * V)) d,
            if (dL : ℕ) = sharedCommonLeft d m then
              ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
                naturalKernelRow hN auxBlock mainBlock S f β (sharedCommonReducedCarrier (Ico V (2 * V)) d)
                  Hs i z d dL dR m t ell sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) (U (i.1, z.1)) hw hL hR
            else 0
        else 0) =
      ∑ p ∈ (supportedLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN auxBlock mainBlock S).filter
        (fun p => labelGate mask ell p.1.val p.2.val),
        ∑ m ∈ reducedRows V d, ∑ t ∈ gapRows V d S, splitSelector d dL m *
          ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β (reducedAnnulus V d)
            Hs ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign rPhi r M
              (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (U p) hw hL hR := by
  have hred : ∀ m ∈ sharedCommonReducedCarrier (Ico V (2 * V)) d, 0 < m :=
    sharedCommonReducedCarrier_pos _ (fun k hk => hV.trans_le (mem_Ico.mp hk).1) d hd
  have hTs : ∀ t ∈ Icc 1 (sharedCommonReducedScale V d / S), 0 < t := fun t ht => (mem_Icc.mp ht).1
  calc
    _ = ∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1,
        ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
          ∑ m ∈ reducedRows V d, ∑ t ∈ gapRows V d S,
            (if labelGate mask ell i.1.val z.1.val then splitSelector d dL m else 0) *
              Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β (reducedAnnulus V d) Hs i z
                d dL dR m t ell sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) (U (i.1, z.1)) hw hL hR := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      by_cases hg : labelGate mask ell i.1.val z.1.val
      · rw [ite_eq_left hg]
        calc
          _ = ∑ m ∈ sharedCommonReducedCarrier (Ico V (2 * V)) d,
              ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
                (if (dL : ℕ) = sharedCommonLeft d m then 1 else 0) *
                  naturalKernelRow hN auxBlock mainBlock S f β (sharedCommonReducedCarrier (Ico V (2 * V)) d)
                    Hs i z d dL dR m t ell sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) (U (i.1, z.1)) hw hL hR := by
            apply sum_congr rfl
            intro m hm
            by_cases he : (dL : ℕ) = sharedCommonLeft d m <;>
              simp only [he, ite_true, ite_false, one_mul, zero_mul, sum_const_zero]
          _ = ∑ m ∈ reducedRows V d, ∑ t ∈ gapRows V d S,
                (if (dL : ℕ) = sharedCommonLeft d m then 1 else 0) *
                  naturalKernelRow hN auxBlock mainBlock S f β (sharedCommonReducedCarrier (Ico V (2 * V)) d)
                    Hs i z d dL dR m t ell sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) (U (i.1, z.1)) hw hL hR :=
            positive_row_sum _ _ hred hTs _
          _ = _ := by
            apply sum_congr rfl
            intro m hm
            apply sum_congr rfl
            intro t ht
            rw [naturalKernelRow_eq, kernelRow_complete_reduced_annulus hN auxBlock mainBlock S f β
              (Ico V (2 * V)) Hs V (Subset.refl _) hβ i z d dL dR m t ell hd]
            simp only [hg, ite_true, splitSelector, reducedAnnulus]
      · simp only [hg, ite_false, zero_mul, sum_const_zero]
    _ = _ := by
      have he := native_root_rows_eq_label_boxes hN auxBlock mainBlock S f β (reducedAnnulus V d) Hs
        (reducedRows V d) (gapRows V d S) d dL dR ell sign rPhi r M U hw hL hR
        (fun p m _ => if labelGate mask ell p.1.val p.2.val then splitSelector d dL m else 0)
      refine he.trans ?_
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hg : labelGate mask ell p.1.val p.2.val
      · simp only [hg, ite_true]
      · simp only [hg, ite_false, zero_mul, sum_const_zero]

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
