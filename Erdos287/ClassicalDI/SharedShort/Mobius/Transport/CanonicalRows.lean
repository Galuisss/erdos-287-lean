import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.NaturalRows
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelBoxProfile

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
  pairProductSchwartz naturalKernelRow
set_option maxHeartbeats 800000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

/-- Canonical common splitting and the original finite frequency sum form one native row. -/
theorem canonical_sum_eq_naturalKernelRow
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d m t ell : ℕ) (hm : 0 < m)
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ h ∈ Hs, ∑ k ∈ Ns with k < m,
      if t ∣ m - k ∧ (m - k) / t ∈ Ico S (2 * S) then
        if ell ∣ (m - k) / t then
          Native.actualSharedCanonicalCommonProfileKernel
            (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock)
            hN f β i z ((m - k) / t) d m k t (sign * (h : ℤ)) rPhi r M C U hw hL hR
        else 0
      else 0) =
      naturalKernelRow hN auxBlock mainBlock S f β Ns Hs i z d
        (sharedCommonLeft d m) (sharedCommonRight d m) m t ell sign rPhi r M C U hw hL hR := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (sharedCommonLeft d m) := ⟨(sharedCommonLeft_pos d m).ne'⟩
  letI : NeZero (sharedCommonRight d m) := ⟨(sharedCommonRight_pos d m).ne'⟩
  rw [naturalKernelRow_eq]
  simp_rw [Native.actualSharedCanonicalCommonProfileKernel_eq_frozen _ hN f β i z _ d
    (sharedCommonLeft d m) (sharedCommonRight d m) m _ t rfl rfl]
  exact frozen_sum_eq_kernelRow hN auxBlock mainBlock S f β Ns Hs i z d _ _ m t ell
    sign rPhi r M C U hw hL hR

/-- Ordered fixed-gcd finite first-Poisson source, transported to literal original-column rows. -/
theorem ordered_static_eq_kernelRows_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (Ns Hs : Finset ℕ) (V B ell : ℕ) (hV : 0 < V) (hS : 0 < S)
    (hNs : Ns ⊆ Ico V (2 * V)) (sign : ℤ) (rPhi r : ℕ)
    {M w L R U : ℝ} (hM : 0 < M) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hU : 6 * M / ((Native.actualSharedStaticPeriod i z 1 : ℝ) * S) ≤ U) :
    (∑ h ∈ Hs, ∑ s ∈ Ico S (2 * S), ∑ m ∈ Ns, ∑ k ∈ Ns with k < m,
      if Nat.gcd m k ≤ B ∧ ell ∣ s then
        Native.actualSharedStaticRawCommonFrequencyKernel
          (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f β
          (pairProductSchwartz rPhi r hM w L R w L R) s i z m k (sign * (h : ℤ)) else 0) =
      ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier Ns d,
        ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
          naturalKernelRow hN auxBlock mainBlock S f β (sharedCommonReducedCarrier Ns d) Hs i z d
            (sharedCommonLeft d m) (sharedCommonRight d m) m t ell sign rPhi r M
              (Native.actualSharedStaticPeriod i z 1 : ℝ) U hw hL hR := by
  have he (h : ℕ) := Native.actualSharedStaticRawCommonFrequency_ordered_box_profile_M0
    (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f β hD i z
    Ns V S B hV hS hNs (fun s _ _ => ell ∣ s) (sign * (h : ℤ)) rPhi r hM hMl hw hL hR hU
  have hsum := sum_congr rfl (fun h (_ : h ∈ Hs) => he h)
  refine Eq.trans ?_ (hsum.trans ?_)
  · apply sum_congr rfl
    intro h hh
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro k hk
    by_cases hg : Nat.gcd m k ≤ B ∧ ell ∣ s
    · simp only [ite_eq_left hg]
    · simp only [ite_eq_right hg]
  · rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have hm0 := sharedCommonReducedCarrier_pos Ns
      (fun k hk => hV.trans_le (mem_Ico.mp (hNs hk)).1) d (mem_Icc.mp hd).1 m hm
    have hc := canonical_sum_eq_naturalKernelRow hN auxBlock mainBlock S f β
      (sharedCommonReducedCarrier Ns d) Hs i z d m t ell hm0 sign rPhi r M
      (Native.actualSharedStaticPeriod i z 1 : ℝ) U hw hL hR
    refine Eq.trans ?_ hc
    apply sum_congr rfl
    intro h hh
    apply sum_congr rfl
    intro k hk
    by_cases hg : t ∣ m - k ∧ (m - k) / t ∈ Ico S (2 * S) <;>
      by_cases hl : ell ∣ (m - k) / t <;>
      simp only [hg, hl, ite_true, ite_false]

/-- The finite ordered main source partitions into the actual common-left divisor boxes. -/
theorem ordered_static_eq_split_kernelRows_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (Ns Hs : Finset ℕ) (V B ell : ℕ) (hV : 0 < V) (hS : 0 < S)
    (hNs : Ns ⊆ Ico V (2 * V)) (sign : ℤ) (rPhi r : ℕ)
    {M w L R U : ℝ} (hM : 0 < M) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hU : 6 * M / ((Native.actualSharedStaticPeriod i z 1 : ℝ) * S) ≤ U) :
    (∑ h ∈ Hs, ∑ s ∈ Ico S (2 * S), ∑ m ∈ Ns, ∑ k ∈ Ns with k < m,
      if Nat.gcd m k ≤ B ∧ ell ∣ s then
        Native.actualSharedStaticRawCommonFrequencyKernel
          (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f β
          (pairProductSchwartz rPhi r hM w L R w L R) s i z m k (sign * (h : ℤ)) else 0) =
      ∑ d ∈ Icc 1 B, ∑ dL ∈ d.divisors,
        ∑ m ∈ sharedCommonReducedCarrier Ns d, if dL = sharedCommonLeft d m then
          ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
            naturalKernelRow hN auxBlock mainBlock S f β (sharedCommonReducedCarrier Ns d) Hs i z d
              dL (d / dL) m t ell sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) U hw hL hR
        else 0 := by
  rw [ordered_static_eq_kernelRows_M0 hN auxBlock mainBlock S f β hD i z Ns Hs V B ell
    hV hS hNs sign rPhi r hM hMl hw hL hR hU]
  apply sum_congr rfl
  intro d hd
  exact naturalKernelRow_common_split hN auxBlock mainBlock S f β _ Hs _ _ i z d ell
    (mem_Icc.mp hd).1 sign rPhi r M (Native.actualSharedStaticPeriod i z 1 : ℝ) U hw hL hR

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
