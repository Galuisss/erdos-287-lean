import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.NaturalRows
import Erdos287.ClassicalDI.SharedShort.Native.LabelBand

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

/-- The actual auxiliary dyad and main/short band supporting the original P guard. -/
def labelSupport (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (l : Dispersion.ActualDensityLabel A e N Aux WF 1) : Prop :=
  l.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock ∧
    Native.actualSharedLabelDyadicBand mainBlock S l

theorem frozenKernel_zero_of_pair_guard
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m k t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m]
    (hp : (i.1.val.2 * s, i.1.val.1) ∉ P ∨ (z.1.val.2 * s, z.1.val.1) ∉ P)
    (h : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Native.actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m k t h rPhi r M C U hw hL hR = 0 := by
  unfold Native.actualSharedFrozenCommonProfileKernel Native.actualSharedStaticPairWeight
  rcases hp with hp | hp <;>
    simp only [ite_eq_right hp, zero_mul, mul_zero, star_zero, ite_self]

theorem kernelRow_zero_of_not_labelSupport
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m]
    (hp : ¬(labelSupport hN auxBlock mainBlock S i.1 ∧ labelSupport hN auxBlock mainBlock S z.1))
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
      d dL dR m t ell sign rPhi r M C U hw hL hR = 0 := by
  unfold Native.actualSharedBeyondBVKernelRow
  apply sum_eq_zero
  intro kh hkh
  split_ifs with hg
  · apply frozenKernel_zero_of_pair_guard
    by_contra hboth
    push_neg at hboth
    have hi := (Native.mem_actualSharedPairCarrier A e N hN auxBlock mainBlock _ _).mp hboth.1
    have hz := (Native.mem_actualSharedPairCarrier A e N hN auxBlock mainBlock _ _).mp hboth.2
    exact hp ⟨⟨hi.2, Native.actualSharedBeyondBVPair_short_band hN auxBlock mainBlock _ _ _ S hboth.1 hg.2.2.1⟩,
      ⟨hz.2, Native.actualSharedBeyondBVPair_short_band hN auxBlock mainBlock _ _ _ S hboth.2 hg.2.2.1⟩⟩
  · rfl

/-- The full original-root sum can be restricted to its actual finite label support. -/
theorem kernelRow_label_support
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m]
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
      d dL dR m t ell sign rPhi r M C U hw hL hR =
      if labelSupport hN auxBlock mainBlock S i.1 ∧ labelSupport hN auxBlock mainBlock S z.1 then
        Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
          d dL dR m t ell sign rPhi r M C U hw hL hR
      else 0 := by
  by_cases hp : labelSupport hN auxBlock mainBlock S i.1 ∧ labelSupport hN auxBlock mainBlock S z.1
  · exact (ite_eq_left hp).symm
  · rw [ite_eq_right hp]
    exact kernelRow_zero_of_not_labelSupport hN auxBlock mainBlock S f β Ns Hs i z
      d dL dR m t ell hp sign rPhi r M C U hw hL hR

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
