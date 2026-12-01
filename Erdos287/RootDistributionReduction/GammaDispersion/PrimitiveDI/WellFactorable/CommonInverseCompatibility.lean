import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorBase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedAuxPrimitive actualSharedLongPrimitive

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedCommonInverseCompatibility_base (i z : ActualDensityRoot A e N Aux WF s)
    (d m n : ℕ) (hm : (d * m).Coprime (actualDensityModulus i))
    (hn : (d * n).Coprime (actualDensityModulus z))
    (hs : s.Coprime (actualSharedFixedModulus i z)) (hgap : m ≡ n [MOD s]) :
    (longInverseResidue (actualDensityModulus i) (actualDensityResidue i) (d * m) ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) (d * n)
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) ↔
      actualSharedFixedBaseGate i z m n := by
  have hbm := hm.of_dvd_right (actualSharedBaseModulus_dvd i z)
  have hbn : (d * n).Coprime (actualSharedBaseModulus i z) := hn.of_dvd_right
    (by rw [actualSharedBaseModulus_symm i z]; exact actualSharedBaseModulus_dvd z i)
  have hd : d.Coprime (actualSharedBaseModulus i z) := hbm.of_dvd_left (dvd_mul_right d m)
  have hc := actualSharedInverseCompatibility_base i z (d * m) (d * n) hm hn hs (hgap.mul_left d)
  have he :
      (longInverseResidue (actualDensityModulus i) (actualDensityResidue i) (d * m) ≡
        longInverseResidue (actualDensityModulus z) (actualDensityResidue z) (d * n)
          [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) ↔
        actualSharedFixedBaseGate i z (d * m) (d * n) :=
    ⟨fun h ↦ ⟨⟨hbm, hbn⟩, hc.mp h⟩, fun h ↦ hc.mpr h.2⟩
  exact he.trans (actualSharedFixedBaseGate_dilate i z d m n hd)

end

end Erdos287.PairPrimeMoment
