import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.LabelSupport
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.CanonicalRows
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.FinitePartition

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
attribute [local irreducible] Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  Dispersion.actualDensityWeight actualPairCarrierRootWeight DICutoff.order
  Native.actualSharedFixedModulus Native.actualSharedBaseModulus Native.actualSharedPrimitive
  Native.actualSharedAuxPrimitive Native.actualSharedLongPrimitive
  Native.actualSharedStaticCommonExpression Native.actualSharedFrozenCommonExpression
attribute [local irreducible] Native.actualSharedStaticRawCommonFrequencyKernel
  Native.actualSharedCanonicalCommonProfileKernel Native.actualSharedFrozenCommonProfileKernel
  Native.actualSharedStaticPeriod Native.actualSharedPairCarrier Native.actualSharedBeyondBVKernelRow
  pairProductSchwartz naturalKernelRow Native.actualSharedLabelStaticPeriod
set_option maxHeartbeats 800000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def supportedLabelPairs (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ) :
    Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) :=
  (univ ×ˢ univ).filter (fun p => labelSupport hN auxBlock mainBlock S p.1 ∧
    labelSupport hN auxBlock mainBlock S p.2)

theorem fullRootPair_sum
    (F : Dispersion.ActualDensityRoot A e N Aux WF 1 →
      Dispersion.ActualDensityRoot A e N Aux WF 1 → ℂ) :
    (∑ i, ∑ z, F i z) =
      ∑ p ∈ (univ ×ˢ univ : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 ×
        Dispersion.ActualDensityLabel A e N Aux WF 1)), ∑ a, ∑ b, F ⟨p.1, a⟩ ⟨p.2, b⟩ := by
  simp only [sum_product, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]

/-- Full auxiliary-root sums are grouped by their original labels and true support. -/
theorem native_root_rows_eq_label_boxes
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (Ms Ts : Finset ℕ+)
    (d : ℕ) (dL dR ell : ℕ+) (sign : ℤ) (rPhi r : ℕ) (M : ℝ)
    (U : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℝ)
    {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (row : (Dispersion.ActualDensityLabel A e N Aux WF 1 ×
      Dispersion.ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1,
      ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1, ∑ m ∈ Ms, ∑ t ∈ Ts,
        row (i.1, z.1) m t * Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
          d dL dR m t ell sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) (U (i.1, z.1)) hw hL hR) =
      ∑ p ∈ supportedLabelPairs hN auxBlock mainBlock S, ∑ m ∈ Ms, ∑ t ∈ Ts, row p m t *
        ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs
          ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign rPhi r M
            (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (U p) hw hL hR := by
  simp_rw [Native.actualSharedStaticPeriod_eq_label]
  rw [fullRootPair_sum]
  calc
    _ = ∑ p ∈ (univ ×ˢ univ : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 ×
          Dispersion.ActualDensityLabel A e N Aux WF 1)),
        ∑ m ∈ Ms, ∑ t ∈ Ts, row p m t *
          ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs
            ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign rPhi r M
              (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (U p) hw hL hR := by
      apply sum_congr rfl
      intro p hp
      simp only [mul_sum]
      simpa only [sum_product] using
        (sum_comm (s := (univ : Finset {a // a ∈ retainedAuxiliaryRoots A e p.1.val.1}) ×ˢ
          (univ : Finset {a // a ∈ retainedAuxiliaryRoots A e p.2.val.1})) (t := Ms ×ˢ Ts)
          (f := fun ab mt => row p mt.1 mt.2 *
            Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs
              ⟨p.1, ab.1⟩ ⟨p.2, ab.2⟩ d dL dR mt.1 mt.2 ell sign rPhi r M
                (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (U p) hw hL hR))
    _ = _ := by
      unfold supportedLabelPairs
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hs : labelSupport hN auxBlock mainBlock S p.1 ∧ labelSupport hN auxBlock mainBlock S p.2
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs]
        apply sum_eq_zero
        intro m hm
        apply sum_eq_zero
        intro t ht
        have hz : ∀ a b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs
            ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign rPhi r M
              (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (U p) hw hL hR = 0 := by
          intro a b
          exact kernelRow_zero_of_not_labelSupport hN auxBlock mainBlock S f β Ns Hs _ _
            d dL dR m t ell hs sign rPhi r M _ (U p) hw hL hR
        simp only [hz, sum_const_zero, mul_zero]

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
