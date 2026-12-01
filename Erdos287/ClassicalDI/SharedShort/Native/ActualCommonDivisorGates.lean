import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WeightPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  SharedShort.actualPairCarrierRootWeight Dispersion.actualDensityWeight actualSharedCommonExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedCommonDifferenceQuotient_spec (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (m n : ℕ) (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    ((m / Nat.gcd m n : ℕ) : ℤ) - (n / Nat.gcd m n : ℕ) =
      (s : ℤ) * PairPrimeMoment.sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n) := by
  let d := Nat.gcd m n
  have he := actualInverseCompatibility_implies_wf_modEq i z m n hm hn hc
  have hs := Nat.dvd_gcd (dvd_mul_left s i.1.val.2) (dvd_mul_left s z.1.val.2)
  have hds : d.Coprime s := (hm.of_dvd_left (Nat.gcd_dvd_left m n)).of_dvd_right
    ((dvd_mul_left s i.1.val.2).trans (actualDensityWFModulus_dvd i))
  have hmul : d * (m / d) ≡ d * (n / d) [MOD s] := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
    exact he.of_dvd hs
  have hr := Nat.ModEq.cancel_left_of_coprime hds.symm.gcd_eq_one hmul
  have hh := Nat.modEq_iff_dvd.mp hr.symm
  simpa only [PairPrimeMoment.sharedShortDifferenceQuotient, mul_comm] using (Int.ediv_mul_cancel hh).symm

def actualSharedCommonGatedPhase (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z) then
      if longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
        longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
          [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)] then
        actualSharedCommonExpression i z m n hm
          (PairPrimeMoment.sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h
      else 0
    else 0
  else 0

theorem actualSharedWeightedPhase_eq_common (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : Dispersion.ActualDensityRoot A e N Aux WF s, Dispersion.actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime s)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
        (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h =
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      actualSharedCommonGatedPhase i z m n h := by
  by_cases hi : SharedShort.actualPairCarrierRootWeight P hN f i = 0
  · simp only [hi, zero_mul]
  by_cases hz : SharedShort.actualPairCarrierRootWeight P hN f z = 0
  · simp only [hz, star_zero, mul_zero, zero_mul]
  have hdi := actualSharedPairWeight_density_ne_zero P hN f i hi
  have hdz := actualSharedPairWeight_density_ne_zero P hN f z hz
  by_cases hu : m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z)
  · by_cases hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
        longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
          [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]
    · have he := actualSharedPairedCRTPhase_eq_common_reciprocal i z m n hm0 hu.1 hu.2 hc
        (actualSharedWeight_composite_squarefree hN f i hdi) (actualSharedWeight_composite_squarefree hN f z hdz)
        (actualSharedShort_coprime_fixed i z (hf i hdi))
        (PairPrimeMoment.sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h
        (actualSharedCommonDifferenceQuotient_spec i z m n hu.1 hu.2 hc)
      simp only [actualSharedCommonGatedPhase, dite_eq_left hm0, ite_eq_left hu, ite_eq_left hc]
      exact congrArg (fun w : ℂ ↦ SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) * w) he
    · simp only [pairedCRTPhase, ite_eq_left hu, dite_eq_right hc, actualSharedCommonGatedPhase,
        dite_eq_left hm0, ite_eq_left hu, ite_eq_right hc, mul_zero]
  · simp only [pairedCRTPhase, ite_eq_right hu, actualSharedCommonGatedPhase,
      dite_eq_left hm0, ite_eq_right hu, mul_zero]

end

end Erdos287.ClassicalDI.SharedShort.Native
