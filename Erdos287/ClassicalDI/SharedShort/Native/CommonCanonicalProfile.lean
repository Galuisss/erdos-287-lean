import Erdos287.ClassicalDI.SharedShort.Native.SharedProfileGeometry
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelZero
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCanonicalProfile

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedClassPeriod actualSharedExpandedClassPeriod actualSharedStaticPeriod
  actualSharedIntegerMain actualSharedStaticRawCommonFrequencyKernel actualSharedFrozenCommonProfileKernel

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedCanonicalCommonProfileKernel (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d m n t : ℕ) (h : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  if hm : 0 < m then
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero (sharedCommonLeft d m) := ⟨(sharedCommonLeft_pos d m).ne'⟩
    letI : NeZero (sharedCommonRight d m) := ⟨(sharedCommonRight_pos d m).ne'⟩
    actualSharedFrozenCommonProfileKernel P hN f β i z s d (sharedCommonLeft d m) (sharedCommonRight d m)
      m n t h rPhi r M C U hw hL hR
  else 0

theorem actualSharedCanonicalCommonProfileKernel_eq_frozen
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hdL : dL = sharedCommonLeft d m) (hdR : dR = sharedCommonRight d m)
    (h : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedCanonicalCommonProfileKernel P hN f β i z s d m n t h rPhi r M C U hw hL hR =
      actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m n t h rPhi r M C U hw hL hR := by
  subst dL
  subst dR
  unfold actualSharedCanonicalCommonProfileKernel
  rw [dif_pos (NeZero.pos m)]

theorem actualSharedCanonicalCommonProfileKernel_zero_of_not_coprime
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d m n t : ℕ) (hmn : ¬m.Coprime n)
    (h : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedCanonicalCommonProfileKernel P hN f β i z s d m n t h rPhi r M C U hw hL hR = 0 := by
  unfold actualSharedCanonicalCommonProfileKernel
  split_ifs with hm
  · letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero (sharedCommonLeft d m) := ⟨(sharedCommonLeft_pos d m).ne'⟩
    letI : NeZero (sharedCommonRight d m) := ⟨(sharedCommonRight_pos d m).ne'⟩
    exact actualSharedFrozenCommonProfileKernel_zero_of_not_coprime P hN f β i z s d _ _ m n t hmn
      h rPhi r M C U hw hL hR
  · rfl

theorem actualSharedStaticRawCommonFrequencyKernel_coprime_profile_M0
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d m n t S : ℕ)
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) (hS : 0 < S) (hs : S ≤ s)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) (h : ℤ) (rPhi r : ℕ) {M w L R U : ℝ}
    (hM : 0 < M) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (hU : 6 * M / ((actualSharedStaticPeriod i z 1 : ℝ) * S) ≤ U) :
    (if m.Coprime n then actualSharedStaticRawCommonFrequencyKernel P hN f β
      (pairProductSchwartz rPhi r hM w L R w L R) s i z (d * m) (d * n) h else 0) =
      actualSharedCanonicalCommonProfileKernel P hN f β i z s d m n t h rPhi r M
        (actualSharedStaticPeriod i z 1 : ℝ) U hw hL hR := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (sharedCommonLeft d m) := ⟨(sharedCommonLeft_pos d m).ne'⟩
  letI : NeZero (sharedCommonRight d m) := ⟨(sharedCommonRight_pos d m).ne'⟩
  by_cases hmn : m.Coprime n
  · rw [ite_eq_left hmn, actualSharedCanonicalCommonProfileKernel_eq_frozen P hN f β i z s d
      (sharedCommonLeft d m) (sharedCommonRight d m) m n t rfl rfl]
    apply actualSharedStaticRawCommonFrequencyKernel_pairProduct_profile P hN f β i z s d _ _ m n t
      (hS.trans_le hs) hd hn ht rfl rfl hmn hgap h rPhi r hM hw hL hR
      (by exact_mod_cast actualSharedStaticPeriod_pos i z (by decide : 0 < (1 : ℕ)))
    · exact actualShared_translation_small_M0 A e hD hN hM hMl d m hd hm
    · exact (sharedWF_profile_interval_upper hM.le
        (by exact_mod_cast actualSharedStaticPeriod_pos i z (by decide : 0 < (1 : ℕ)))
        (by exact_mod_cast hS) le_rfl (by exact_mod_cast hs)).trans hU
    · exact actualSharedStaticPeriod_real_factor i z s
  · rw [ite_eq_right hmn, actualSharedCanonicalCommonProfileKernel_zero_of_not_coprime P hN f β i z s d m n t hmn]

end
end Erdos287.ClassicalDI.SharedShort.Native
