import Erdos287.ClassicalDI.SharedShort.Native.CommonCanonicalProfile
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelBox
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelBoxProfile

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedStaticCommonExpression actualSharedFrozenCommonExpression actualSharedStaticRawCommonFrequencyKernel
  actualSharedStaticPeriod actualSharedCanonicalCommonProfileKernel

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedStaticRawCommonFrequency_ordered_box_profile_M0
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (Ns : Finset ℕ) (V S B : ℕ) (hV : 0 < V) (hS : 0 < S) (hNs : Ns ⊆ Ico V (2 * V))
    (mask : ℕ → ℕ → ℕ → Prop) (h : ℤ) (rPhi r : ℕ) {M w L R U : ℝ}
    (hM : 0 < M) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hU : 6 * M / ((actualSharedStaticPeriod i z 1 : ℝ) * S) ≤ U) :
    (∑ s ∈ Ico S (2 * S), ∑ m ∈ Ns, ∑ n ∈ Ns with n < m,
      if Nat.gcd m n ≤ B ∧ mask s m n then
        actualSharedStaticRawCommonFrequencyKernel P hN f β
          (pairProductSchwartz rPhi r hM w L R w L R) s i z m n h else 0) =
      ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier Ns d,
        ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
          ∑ n ∈ sharedCommonReducedCarrier Ns d with n < m,
            if t ∣ m - n ∧ (m - n) / t ∈ Ico S (2 * S) then
              if mask ((m - n) / t) (d * m) (d * n) then
                actualSharedCanonicalCommonProfileKernel P hN f β i z ((m - n) / t) d m n t h rPhi r M
                  (actualSharedStaticPeriod i z 1 : ℝ) U hw hL hR
              else 0
            else 0 := by
  rw [actualSharedStaticRawCommonFrequency_ordered_fixed_gcd_box P hN f β _ i z Ns V S B hV hS hNs mask h]
  apply sum_congr rfl
  intro d hd
  have hd0 := (mem_Icc.mp hd).1
  have hpos : ∀ n ∈ Ns, 0 < n := fun n hn ↦ hV.trans_le (mem_Ico.mp (hNs hn)).1
  apply sum_congr rfl
  intro m hm
  have hm0 := sharedCommonReducedCarrier_pos Ns hpos d hd0 m hm
  apply sum_congr rfl
  intro t ht
  have ht0 := (mem_Icc.mp ht).1
  apply sum_congr rfl
  intro n hn
  have hn0 := sharedCommonReducedCarrier_pos Ns hpos d hd0 n (mem_filter.mp hn).1
  have hnm := (mem_filter.mp hn).2
  by_cases hg : t ∣ m - n ∧ (m - n) / t ∈ Ico S (2 * S)
  · rw [ite_eq_left hg]
    have hgap : (m : ℤ) - n = (((m - n) / t : ℕ) : ℤ) * t := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hg.1, Int.ofNat_sub hnm.le]
    have he := actualSharedStaticRawCommonFrequencyKernel_coprime_profile_M0 P hN f β hD i z
      ((m - n) / t) d m n t S hd0 hm0 hn0 ht0 hS (mem_Ico.mp hg.2).1 hgap h rPhi r hM hMl hw hL hR hU
    by_cases hmaska : mask ((m - n) / t) (d * m) (d * n)
    · simpa only [ite_eq_left hg, hmaska, and_true, ite_true] using he
    · have hbad : ¬(m.Coprime n ∧ mask ((m - n) / t) (d * m) (d * n)) := fun hh ↦ hmaska hh.2
      simp only [ite_eq_right hbad, ite_eq_right hmaska, ite_self]
  · simp only [ite_eq_right hg]

end
end Erdos287.ClassicalDI.SharedShort.Native
