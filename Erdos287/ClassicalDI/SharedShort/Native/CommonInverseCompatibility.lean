import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorBase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedAuxPrimitive actualSharedLongPrimitive

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedCommonInverseCompatibility_base (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (d m n : ℕ) (hm : (d * m).Coprime (Dispersion.actualDensityModulus i))
    (hn : (d * n).Coprime (Dispersion.actualDensityModulus z))
    (hs : s.Coprime (actualSharedFixedModulus i z)) (hgap : m ≡ n [MOD s]) :
    (longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) (d * m) ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) (d * n)
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) ↔
      actualSharedFixedBaseGate i z m n := by
  have hbm := hm.of_dvd_right (actualSharedBaseModulus_dvd i z)
  have hbn : (d * n).Coprime (actualSharedBaseModulus i z) := hn.of_dvd_right
    (by rw [actualSharedBaseModulus_symm i z]; exact actualSharedBaseModulus_dvd z i)
  have hd : d.Coprime (actualSharedBaseModulus i z) := hbm.of_dvd_left (dvd_mul_right d m)
  have hc := actualSharedInverseCompatibility_base i z (d * m) (d * n) hm hn hs (hgap.mul_left d)
  have he :
      (longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) (d * m) ≡
        longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) (d * n)
          [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) ↔
        actualSharedFixedBaseGate i z (d * m) (d * n) :=
    ⟨fun h ↦ ⟨⟨hbm, hbn⟩, hc.mp h⟩, fun h ↦ hc.mpr h.2⟩
  exact he.trans (actualSharedFixedBaseGate_dilate i z d m n hd)

end

end Erdos287.ClassicalDI.SharedShort.Native
