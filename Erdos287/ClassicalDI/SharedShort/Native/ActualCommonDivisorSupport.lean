import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorSplit

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedCommonDivisor_coprime_factors (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (m n d : ℕ) (hdm : d ∣ m) (hdn : d ∣ n)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z)) :
    d.Coprime (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z *
      (actualSharedAuxPrimitive z i * (actualSharedLongPrimitive i z * actualSharedLongPrimitive z i * s)))) := by
  have hΔ := (actualSharedLeft_coprime_fixed i z m hm).of_dvd_left hdm
  have hU := (hm.of_dvd_left hdm).of_dvd_right (actualSharedPrimitive_dvd_modulus i z)
  have hV := (hn.of_dvd_left hdn).of_dvd_right (actualSharedPrimitive_dvd_modulus z i)
  rw [actualSharedPrimitive_factor i z] at hU
  rw [actualSharedPrimitive_factor z i] at hV
  have hs := (hm.of_dvd_left hdm).of_dvd_right
    ((dvd_mul_left s i.1.val.2).trans (actualDensityWFModulus_dvd i))
  exact hΔ.mul_right ((hU.of_dvd_right (dvd_mul_right _ _)).mul_right
    ((hV.of_dvd_right (dvd_mul_right _ _)).mul_right
      (((hU.of_dvd_right (dvd_mul_left _ _)).mul_right
        (hV.of_dvd_right (dvd_mul_left _ _))).mul_right hs)))

theorem actualSharedGcdReduced_support (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (m n : ℕ) (hm0 : 0 < m)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z)) :
    0 < Nat.gcd m n ∧
      (m / Nat.gcd m n).Coprime (Dispersion.actualDensityModulus i) ∧
      (n / Nat.gcd m n).Coprime (Dispersion.actualDensityModulus z) ∧
      (m / Nat.gcd m n).Coprime (n / Nat.gcd m n) ∧
      (Nat.gcd m n).Coprime (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z *
        (actualSharedAuxPrimitive z i * (actualSharedLongPrimitive i z * actualSharedLongPrimitive z i * s)))) := by
  have hd := Nat.gcd_pos_of_pos_left n hm0
  exact ⟨hd,
    hm.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n)),
    hn.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m n)),
    Nat.coprime_div_gcd_div_gcd hd,
    actualSharedCommonDivisor_coprime_factors i z m n (Nat.gcd m n)
      (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) hm hn⟩

end

end Erdos287.ClassicalDI.SharedShort.Native
