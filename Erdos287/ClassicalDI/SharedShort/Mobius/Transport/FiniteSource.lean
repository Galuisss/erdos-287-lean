import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.CanonicalRows
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedFrequencies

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

/-- The original raw finite first-Poisson family. -/
def finiteRawRootSource (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C Ns : Finset ℕ) (β : ℕ → ℂ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (H : ℕ) : ℂ :=
  ∑ h ∈ DIPoisson.finiteFrequencies H, ∑ s ∈ C, if h = 0 then 0 else
    typeIISharedPairProductFrequencyFamily
      (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue
      (actualPairCarrierRootWeight P hN f) Ns β (mask s) rPhi r hM w L R h

theorem finiteRawRootSource_signed (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C Ns : Finset ℕ) (β : ℕ → ℂ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (H : ℕ) :
    finiteRawRootSource P hN f C Ns β mask rPhi r hM w L R H =
      ∑ negative : Bool, ∑ h ∈ Icc 1 H, ∑ s ∈ C,
        typeIISharedPairProductFrequencyFamily
          (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
          Dispersion.actualDensityModulus Dispersion.actualDensityResidue
          (actualPairCarrierRootWeight P hN f) Ns β (mask s) rPhi r hM w L R
            (typeIFirstSignedFrequency negative h) := by
  unfold finiteRawRootSource
  rw [← sum_erase_add _ _ (show (0 : ℤ) ∈ DIPoisson.finiteFrequencies H by simp)]
  simp only [ite_true, sum_const_zero, add_zero]
  rw [← finiteFrequencies_signed_sum]
  apply sum_congr rfl
  intro negative hn
  apply sum_congr rfl
  intro h hh
  have hne : typeIFirstSignedFrequency negative h ≠ 0 := by
    have hp := (mem_Icc.mp hh).1
    cases negative <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [if_neg hne]

/-- Label gates and the original ℓ divisor remain outside the ordered matrix. -/
def labelGate (mask : (ℕ × ℕ) → (ℕ × ℕ) → Prop) (ell : ℕ)
    (p q : ℕ × ℕ) : Prop := mask p q ∧ ell ∣ p.2 * q.2

/-- The finite cutoff main term, before changing any root or coefficient coordinates. -/
def finiteCutoffOrderedSource
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (Ns : Finset ℕ) (β : ℕ → ℂ) (B D : ℕ)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (H : ℕ) : ℂ :=
  ∑ ell ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ell : ℂ) *
    finiteRawRootSource (A := A) (e := e) (Aux := Aux) (WF := WF) (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f
      (Ico S (2 * S)) Ns β
      (fun s i z m k => ((Nat.gcd m k ≤ D ∧ ell ∣ s) ∧ k < m ∧ labelGate mask ell i.1.val z.1.val) ∧
        s.Coprime (Native.actualSharedFixedModulus i z)) rPhi r hM w L R H

private theorem staticRoot_val {s : ℕ} (i : Dispersion.ActualDensityRoot A e N Aux WF s) :
    (Native.actualSharedStaticRoot i).1.val = i.1.val := rfl

theorem raw_ordered_frequency_static
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (Ns : Finset ℕ) (hNs : ∀ m ∈ Ns, 0 < m) (β : ℕ → ℂ)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → Prop) (D ell s : ℕ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) Ns β
      (fun i z m k => ((Nat.gcd m k ≤ D ∧ ell ∣ s) ∧ k < m ∧ labelGate mask ell i.1.val z.1.val) ∧
        s.Coprime (Native.actualSharedFixedModulus i z)) rPhi r hM w L R h =
      ∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1,
        ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
          if labelGate mask ell i.1.val z.1.val then
            ∑ m ∈ Ns, ∑ k ∈ Ns with k < m,
              if Nat.gcd m k ≤ D ∧ ell ∣ s then
                Native.actualSharedStaticRawCommonFrequencyKernel P hN f β
                  (pairProductSchwartz rPhi r hM w L R w L R) s i z m k h else 0
          else 0 := by
  have he := Native.actualShared_raw_frequency_eq_static (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f s Ns hNs β
    (fun i z m k => (Nat.gcd m k ≤ D ∧ ell ∣ s) ∧ k < m ∧ labelGate mask ell i.1.val z.1.val)
    rPhi r hM w L R h
  simp only [staticRoot_val] at he
  refine he.trans ?_
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hg : labelGate mask ell i.1.val z.1.val
  · rw [ite_eq_left hg]
    apply sum_congr rfl
    intro m hm
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    by_cases ho : k < m <;> by_cases ha : Nat.gcd m k ≤ D ∧ ell ∣ s <;>
      simp only [hg, ho, ha, true_and, false_and, and_true, and_false, ite_true, ite_false]
  · simp only [hg, and_false, ite_false, sum_const_zero]

private theorem swap_finite_pairs {ι κ μ ν E : Type*} [DecidableEq ι] [DecidableEq κ]
    [DecidableEq μ] [DecidableEq ν] [AddCommMonoid E]
    (I : Finset ι) (J : Finset κ) (K : Finset μ) (L : Finset ν) (F : ι → κ → μ → ν → E) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, ∑ l ∈ L, F i j k l) =
      ∑ k ∈ K, ∑ l ∈ L, ∑ i ∈ I, ∑ j ∈ J, F i j k l := by
  simpa only [sum_product] using
    (sum_comm (s := I ×ˢ J) (t := K ×ˢ L) (f := fun p q => F p.1 p.2 q.1 q.2))

/-- Exact signed/ordered/gcd-reduced/common-split transport of the cutoff main source. -/
theorem finiteCutoffOrderedSource_eq_split_kernelRows_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (Ns : Finset ℕ) (V B D H : ℕ) (hV : 0 < V) (hS : 0 < S) (hNs : Ns ⊆ Ico V (2 * V))
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → Prop) (rPhi r : ℕ)
    {M w L R : ℝ}
    (U : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℝ)
    (hM : 0 < M) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hU : ∀ ell ∈ Icc 1 (B * B), ∀ i z : Dispersion.ActualDensityRoot A e N Aux WF 1,
      labelGate mask ell i.1.val z.1.val →
      6 * M / ((Native.actualSharedStaticPeriod i z 1 : ℝ) * S) ≤ U (i.1, z.1)) :
    finiteCutoffOrderedSource (A := A) (e := e) (Aux := Aux) (WF := WF) hN auxBlock mainBlock S f Ns β B D mask rPhi r hM w L R H =
      ∑ ell ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ell : ℂ) *
        ∑ negative : Bool,
          ∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1,
            ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
              if labelGate mask ell i.1.val z.1.val then
                ∑ d ∈ Icc 1 D, ∑ dL ∈ d.divisors,
                  ∑ m ∈ sharedCommonReducedCarrier Ns d, if dL = sharedCommonLeft d m then
                    ∑ t ∈ Icc 1 (sharedCommonReducedScale V d / S),
                      naturalKernelRow hN auxBlock mainBlock S f β (sharedCommonReducedCarrier Ns d) (Icc 1 H)
                        i z d dL (d / dL) m t ell (if negative then -1 else 1) rPhi r M
                          (Native.actualSharedStaticPeriod i z 1 : ℝ) (U (i.1, z.1)) hw hL hR
                  else 0
              else 0 := by
  unfold finiteCutoffOrderedSource
  apply sum_congr rfl
  intro ell hell
  apply congrArg ((ArithmeticFunction.moebius ell : ℂ) * ·)
  rw [finiteRawRootSource_signed]
  apply sum_congr rfl
  intro negative hn
  simp_rw [raw_ordered_frequency_static _ hN f Ns
    (fun m hm => hV.trans_le (mem_Ico.mp (hNs hm)).1) β mask D ell]
  rw [swap_finite_pairs]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hg : labelGate mask ell i.1.val z.1.val
  · simp only [ite_eq_left hg]
    simpa only [typeIFirstSignedFrequency, ite_mul, neg_one_mul, one_mul] using
      ordered_static_eq_split_kernelRows_M0 (U := U (i.1, z.1)) hN auxBlock mainBlock S f β hD i z Ns (Icc 1 H)
        V D ell hV hS hNs (if negative then -1 else 1) rPhi r hM hMl hw hL hR (hU ell hell i z hg)
  · simp only [ite_eq_right hg, sum_const_zero]

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
