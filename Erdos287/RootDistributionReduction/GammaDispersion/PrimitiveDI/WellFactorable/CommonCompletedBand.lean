import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassEmpty
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelBand
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompletedCore

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedExpandedClassRow_empty_left (Hg Ns Hs : Finset ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (s : ℕ → ℕ)
    (β : ℕ → ℂ) (τ x y : ℝ) :
    actualSharedExpandedClassRow ∅ Hg Ns Hs i z dL dR m t ℓ sign s β τ x y = 0 := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedExpandedClassRow
  exact sharedShortCompletedClassRow_empty_left Hg Ns Hs (actualSharedBaseGates i z)
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m t ℓ
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) sign s
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    β τ x y (sign * actualSharedIntegerMain A e * t)

theorem actualSharedBeyondBVCompletedCore_zero_of_not_band
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (d dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) (M T Cmin Cmax C : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ)
    (hband : ¬(actualSharedLabelDyadicBand mainBlock S i.1 ∧ actualSharedLabelDyadicBand mainBlock S z.1)) :
    actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF i z d dL dR m t ℓ sign r M T Cmin Cmax C hw hL hR p x y = 0 := by
  have he := actualSharedBeyondBVClassInterval_empty_of_not_band hN auxBlock mainBlock S m t i z hi hz ht hS Ns hband
  simp only [actualSharedBeyondBVCompletedCore, he, actualSharedExpandedClassRow_empty_left,
    mul_zero, sum_const_zero, ite_self]

end
end Erdos287.PairPrimeMoment
