import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedLevels
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierZero
import Erdos287.RootDistributionReduction.ModerateTypeI.CanonicalPhases

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedPairWeight_density_ne_zero (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : Dispersion.ActualDensityRoot A e N S T short) (hi : SharedShort.actualPairCarrierRootWeight P hN f i ≠ 0) :
    Dispersion.actualDensityWeight hN f i ≠ 0 := by
  unfold SharedShort.actualPairCarrierRootWeight at hi
  split_ifs at hi
  · exact hi
  · exact (hi rfl).elim

theorem actualSharedPrimitives_coprime (i z : Dispersion.ActualDensityRoot A e N S T short) :
    (actualSharedPrimitive i z).Coprime (actualSharedPrimitive z i) := by
  simpa only [actualSharedPrimitive, actualSharedOverlap, Nat.gcd_comm (actualSharedComposite z)] using
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (actualSharedComposite z) (actualSharedComposite_pos i))

theorem actualSharedWeight_main_squarefree (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (i : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN f i ≠ 0) : Squarefree i.1.val.2 := by
  by_contra hs
  apply hi
  simp only [Dispersion.actualDensityWeight, retainedRootWFWeight, squarefreeArithmeticFactor_apply,
    ite_eq_right hs, mul_zero]

theorem actualSharedWeight_composite_squarefree (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (i : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN f i ≠ 0) : Squarefree (actualSharedComposite i) := by
  have har : i.1.val.1.Coprime i.1.val.2 :=
    ((Dispersion.actualDensityLabel_good i.1).2.2.2.2.1.of_dvd_left (dvd_mul_right i.1.val.2 short)
      |>.of_dvd_right (dvd_mul_left i.1.val.1 _)).symm
  exact (Nat.squarefree_mul_iff).mpr ⟨har, (Dispersion.actualDensityLabel_good i.1).1,
    actualSharedWeight_main_squarefree hN f i hi⟩

theorem actualSharedComposite_coprime_fixed (i : Dispersion.ActualDensityRoot A e N S T short) :
    (actualSharedComposite i).Coprime
      (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))) := by
  have hi := Dispersion.actualDensityLabel_good i.1
  let W := preSieveModulus (SieveModel.preCutoff) A.modulus
  have haW : i.1.val.1.Coprime W := hi.2.1
  have hrW : i.1.val.2.Coprime W :=
    (hi.2.2.2.2.1.of_dvd_left (dvd_mul_right i.1.val.2 short)).of_dvd_right
      (dvd_mul_right W i.1.val.1)
  have haI : i.1.val.1.Coprime (A.primeSlopes (e (.inl 0))) :=
    (slope_coprime_of_coprime_preSieve A (SieveModel.preCutoff) (e (.inl 0)) haW).symm
  have haJ : i.1.val.1.Coprime (A.primeSlopes (e (.inl 1))) :=
    (slope_coprime_of_coprime_preSieve A (SieveModel.preCutoff) (e (.inl 1)) haW).symm
  have hrI : i.1.val.2.Coprime (A.primeSlopes (e (.inl 0))) :=
    (slope_coprime_of_coprime_preSieve A (SieveModel.preCutoff) (e (.inl 0)) hrW).symm
  have hrJ : i.1.val.2.Coprime (A.primeSlopes (e (.inl 1))) :=
    (hi.2.2.2.2.2.of_dvd_right (dvd_mul_right i.1.val.2 short)).symm
  have hh := (haJ.mul_right (haI.mul_right haW)).mul_left (hrJ.mul_right (hrI.mul_right hrW))
  simpa only [actualSharedComposite, Dispersion.zeroModeFixedModulus, SieveModel.modulus, W] using hh

theorem actualSharedPrimitive_coprime_base (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN f i ≠ 0) :
    (actualSharedPrimitive i z).Coprime
      (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedOverlap i z) := by
  have hdiv : actualSharedPrimitive i z ∣ actualSharedComposite i :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hfixed := (actualSharedComposite_coprime_fixed i).of_dvd_left hdiv
  have hg := (Nat.coprime_div_gcd_of_squarefree (actualSharedWeight_composite_squarefree hN f i hi)
    (actualSharedComposite_pos z).ne').of_dvd_right (Nat.gcd_dvd_right (actualSharedComposite i) (actualSharedComposite z))
  exact hfixed.mul_right hg

end

end Erdos287.ClassicalDI.SharedShort.Native
