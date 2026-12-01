import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.NaturalRows
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonReducedGeometry

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Native.actualSharedFixedModulus Native.actualSharedAuxPrimitive Native.actualSharedLongPrimitive
  Native.actualSharedIntegerMain Native.actualSharedIntegerAux Native.actualSharedIntegerBase
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem frozenKernel_zero_of_column
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m k t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m]
    (hβ : β (d * m) = 0 ∨ β (d * k) = 0)
    (h : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Native.actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m k t h rPhi r M C U hw hL hR = 0 := by
  unfold Native.actualSharedFrozenCommonProfileKernel
  have hz (p : ℝ × ℝ) (x v : ℝ) :
      Native.actualSharedFrozenCommonProfileIntegrand i z s dL dR m k t h rPhi r
        ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
        (fun u => β (d * u)) (fun u => β (d * u)) p x v = 0 := by
    unfold Native.actualSharedFrozenCommonProfileIntegrand sharedWFFullProfileIntegrand
      maskedMellinMatrix mellinTwistedCoefficient
    rcases hβ with hβ | hβ <;>
      simp only [hβ, ite_true, zero_mul, mul_zero, star_zero]
  simp only [hz, integral_zero, mul_zero, ite_self]

/-- Enlarging the reduced carrier preserves the literal row by original-column zero support. -/
theorem kernelRow_extend_reduced_carrier
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Ns' Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d)
    (hNs : sharedCommonReducedCarrier Ns d ⊆ Ns')
    (hβ : ∀ k, k ∉ Ns → β k = 0)
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β
      (sharedCommonReducedCarrier Ns d) Hs i z d dL dR m t ell sign rPhi r M C U hw hL hR =
      Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β
        Ns' Hs i z d dL dR m t ell sign rPhi r M C U hw hL hR := by
  unfold Native.actualSharedBeyondBVKernelRow
  apply sum_subset (product_subset_product hNs (Subset.refl Hs))
  intro kh hkh hnot
  have hk : kh.1 ∉ sharedCommonReducedCarrier Ns d := by
    intro hk
    exact hnot (mem_product.mpr ⟨hk, (mem_product.mp hkh).2⟩)
  have hb : β (d * kh.1) = 0 := hβ _ (fun hh => hk ((mem_sharedCommonReducedCarrier Ns d hd kh.1).mpr hh))
  split_ifs
  · exact frozenKernel_zero_of_column _ hN f β i z _ d dL dR m kh.1 t (Or.inr hb)
      _ rPhi r M C U hw hL hR
  · rfl

/-- The completion annulus keeps the original β(dn), and hence the original root mass. -/
theorem kernelRow_complete_reduced_annulus
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (V : ℕ)
    (hNs : Ns ⊆ Ico V (2 * V)) (hβ : ∀ k, k ∉ Ns → β k = 0)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d)
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β
      (sharedCommonReducedCarrier Ns d) Hs i z d dL dR m t ell sign rPhi r M C U hw hL hR =
      Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β
        (Ico (sharedCommonReducedScale V d) (2 * sharedCommonReducedScale V d)) Hs
        i z d dL dR m t ell sign rPhi r M C U hw hL hR :=
  kernelRow_extend_reduced_carrier hN auxBlock mainBlock S f β Ns _ Hs i z d dL dR m t ell hd
    (sharedCommonReducedCarrier_dyadic Ns V d hd hNs) hβ sign rPhi r M C U hw hL hR

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
