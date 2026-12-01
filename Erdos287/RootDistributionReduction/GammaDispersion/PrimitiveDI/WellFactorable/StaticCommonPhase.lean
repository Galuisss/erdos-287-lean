import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorBase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticParameters

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedReducedCoefficient

set_option maxHeartbeats 30000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedFrozenCommonExpression (i z : ActualDensityRoot A e N Aux WF 1)
    (s dL dR m n : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (t h : ℤ) : ℂ := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  exact sharedWFFullExpression (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m n
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) t h

def actualSharedStaticCommonExpression (i z : ActualDensityRoot A e N Aux WF 1)
    (s m n : ℕ) (hm0 : 0 < m) (t h : ℤ) : ℂ := by
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  letI : NeZero dL := ⟨(sharedCommonLeft_pos d m').ne'⟩
  letI : NeZero dR := ⟨(sharedCommonRight_pos d m').ne'⟩
  letI : NeZero m' := ⟨(Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm0)).ne'⟩
  exact actualSharedFrozenCommonExpression i z s dL dR m' n' t h

theorem actualSharedCommonExpression_dynamic_normalized (i z : ActualDensityRoot A e N Aux WF 1) (s : ℕ)
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (actualDensityModulus (actualSharedDynamicRoot i hi))) (t h : ℤ) :
    actualSharedCommonExpression (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n hm0 t h =
      actualSharedStaticCommonExpression i z s m n hm0 t h := by
  let d := Nat.gcd m n
  let m' := m / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero dL := ⟨(sharedCommonLeft_pos d m').ne'⟩
  letI : NeZero dR := ⟨(sharedCommonRight_pos d m').ne'⟩
  letI : NeZero m' := ⟨(Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm0)).ne'⟩
  have hb := actualSharedIntegerBase_gcd (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n hm
  have hb' : (((d : ℤ) * actualSharedIntegerBase i z m : ℤ) : ZMod (actualSharedFixedModulus i z)) =
      (actualSharedIntegerBase i z m' : ZMod (actualSharedFixedModulus i z)) := by
    have hbd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hb
    simp only [actualSharedFixedModulus_dynamic, actualSharedIntegerBase_dynamic] at hbd
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hbd
  unfold actualSharedCommonExpression actualSharedStaticCommonExpression actualSharedFrozenCommonExpression
  simp only [actualSharedFixedModulus_dynamic, actualSharedAuxPrimitive_dynamic, actualSharedLongPrimitive_dynamic,
    actualSharedIntegerAux_dynamic, actualSharedIntegerBase_dynamic]
  exact sharedWFFullExpression_base_congr (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m' (n / d)
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    ((d : ℤ) * actualSharedIntegerBase i z m) (actualSharedIntegerBase i z m') t h hb'

end

end Erdos287.PairPrimeMoment
