import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelReindex
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelBox

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedStaticCommonExpression actualSharedFrozenCommonExpression actualSharedStaticRawCommonFrequencyKernel

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedStaticRawCommonFrequency_ordered_fixed_gcd_box
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (Ns : Finset ℕ) (V S B : ℕ) (hV : 0 < V) (hS : 0 < S) (hNs : Ns ⊆ Ico V (2 * V))
    (mask : ℕ → ℕ → ℕ → Prop) (h : ℤ) :
    (∑ s ∈ Ico S (2 * S), ∑ m ∈ Ns, ∑ n ∈ Ns with n < m,
      if Nat.gcd m n ≤ B ∧ mask s m n then
        actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z m n h else 0) =
      ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier Ns d,
        ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
          ∑ n ∈ sharedCommonReducedCarrier Ns d with n < m,
            if t ∣ m - n ∧ (m - n) / t ∈ Ico S (2 * S) then
              if m.Coprime n ∧ mask ((m - n) / t) (d * m) (d * n) then
                actualSharedStaticRawCommonFrequencyKernel P hN f β ψ ((m - n) / t) i z (d * m) (d * n) h
              else 0
            else 0 := by
  have hpos : ∀ n ∈ Ns, 0 < n := fun n hn ↦ hV.trans_le (mem_Ico.mp (hNs hn)).1
  calc
    _ = ∑ s ∈ Ico S (2 * S), ∑ d ∈ Icc 1 B,
        ∑ m ∈ sharedCommonReducedCarrier Ns d, ∑ n ∈ sharedCommonReducedCarrier Ns d with n < m,
          if m.Coprime n ∧ mask s (d * m) (d * n) then
            actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z (d * m) (d * n) h else 0 := by
      apply sum_congr rfl
      intro s hs
      calc
        _ = ∑ m ∈ Ns, ∑ n ∈ Ns with n < m, if Nat.gcd m n ≤ B then
            (if mask s m n then actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z m n h else 0)
          else 0 := by
          apply sum_congr rfl
          intro m hm
          apply sum_congr rfl
          intro n hn
          by_cases hg : Nat.gcd m n ≤ B <;> by_cases hmask : mask s m n <;>
            simp only [hg, hmask, true_and, false_and, and_true, and_false, ite_true, ite_false, ite_self]
        _ = _ := by
          rw [sharedCommonFixedGcd_ordered_sum Ns hpos B]
          apply sum_congr rfl
          intro d hd
          apply sum_congr rfl
          intro m hm
          apply sum_congr rfl
          intro n hn
          by_cases hg : m.Coprime n <;> by_cases hmask : mask s (d * m) (d * n) <;>
            simp only [hg, hmask, true_and, false_and, and_true, and_false, ite_true, ite_false, ite_self]
    _ = ∑ d ∈ Icc 1 B, ∑ s ∈ Ico S (2 * S),
        ∑ m ∈ sharedCommonReducedCarrier Ns d, ∑ n ∈ sharedCommonReducedCarrier Ns d with n < m,
          if m.Coprime n ∧ mask s (d * m) (d * n) then
            actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z (d * m) (d * n) h else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      apply ordered_short_matrix_box_reindex _ _ S hS
        (sharedCommonReducedCarrier_dyadic Ns V d (mem_Icc.mp hd).1 hNs)
      intro s hs m hm n hn hgap
      by_cases hg : m.Coprime n ∧ mask s (d * m) (d * n)
      · rw [ite_eq_left hg]
        exact actualSharedStaticRawCommonFrequencyKernel_zero_of_not_reduced_modEq P hN f β ψ s d i z m n
          (mem_Icc.mp hd).1 (sharedCommonReducedCarrier_pos Ns hpos d (mem_Icc.mp hd).1 m hm) hg.1 hgap h
      · exact ite_eq_right hg

end
end Erdos287.ClassicalDI.SharedShort.Native
