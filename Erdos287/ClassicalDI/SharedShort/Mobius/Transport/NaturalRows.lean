import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonSplitRows

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

/-- The literal native row, extended by zero to natural split parameters. -/
def naturalKernelRow
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  if hp : 0 < dL ∧ 0 < dR ∧ 0 < m then
    letI : NeZero dL := ⟨hp.1.ne'⟩
    letI : NeZero dR := ⟨hp.2.1.ne'⟩
    letI : NeZero m := ⟨hp.2.2.ne'⟩
    Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
      d dL dR m t ell sign rPhi r M C U hw hL hR
  else 0

theorem naturalKernelRow_eq
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    naturalKernelRow hN auxBlock mainBlock S f β Ns Hs i z d dL dR m t ell sign rPhi r M C U hw hL hR =
      Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
        d dL dR m t ell sign rPhi r M C U hw hL hR := by
  unfold naturalKernelRow
  rw [dite_eq_left ⟨NeZero.pos dL, NeZero.pos dR, NeZero.pos m⟩]

/-- The short divisibility condition becomes the native compatible row gate. -/
theorem frozen_sum_eq_kernelRow
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ell : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ h ∈ Hs, ∑ k ∈ Ns with k < m,
      if t ∣ m - k ∧ (m - k) / t ∈ Ico S (2 * S) then
        if ell ∣ (m - k) / t then
          Native.actualSharedFrozenCommonProfileKernel
            (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock)
            hN f β i z ((m - k) / t) d dL dR m k t (sign * (h : ℤ)) rPhi r M C U hw hL hR
        else 0
      else 0) =
      Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z
        d dL dR m t ell sign rPhi r M C U hw hL hR := by
  unfold Native.actualSharedBeyondBVKernelRow
  rw [sum_product, sum_comm, sum_filter]
  apply sum_congr rfl
  intro k hk
  by_cases hkm : k < m
  · rw [ite_eq_left hkm]
    apply sum_congr rfl
    intro h hh
    by_cases hg : t ∣ m - k ∧ (m - k) / t ∈ Ico S (2 * S) <;>
      by_cases hell : ell ∣ (m - k) / t <;>
      simp only [Prod.fst, Prod.snd, hkm, hg, hell, true_and, false_and,
        and_true, and_false, ite_true, ite_false]
  · simp only [Prod.fst, hkm, false_and, ite_false, sum_const_zero]

/-- Common splitting uses each original row once, with its original coefficient column. -/
theorem naturalKernelRow_common_split
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs Ms Ts : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d ell : ℕ) (hd : 0 < d)
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ m ∈ Ms, ∑ t ∈ Ts,
      naturalKernelRow hN auxBlock mainBlock S f β Ns Hs i z d
        (sharedCommonLeft d m) (sharedCommonRight d m) m t ell sign rPhi r M C U hw hL hR) =
      ∑ dL ∈ d.divisors, ∑ m ∈ Ms, if dL = sharedCommonLeft d m then
        ∑ t ∈ Ts, naturalKernelRow hN auxBlock mainBlock S f β Ns Hs i z
          d dL (d / dL) m t ell sign rPhi r M C U hw hL hR else 0 := by
  exact sharedCommonSplit_rows d hd Ms (fun dL dR m =>
    ∑ t ∈ Ts, naturalKernelRow hN auxBlock mainBlock S f β Ns Hs i z
      d dL dR m t ell sign rPhi r M C U hw hL hR)

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
