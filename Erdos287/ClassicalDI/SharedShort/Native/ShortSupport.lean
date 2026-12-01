import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCoprime
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Rows

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedWeight_main_nonzero (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (i : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN f i ≠ 0) : f i.1.val.2 ≠ 0 := by
  intro hf
  apply hi
  simp only [Dispersion.actualDensityWeight, retainedRootWFWeight, squarefreeArithmeticFactor_apply,
    hf, ite_self, mul_zero]

theorem actualSharedRootShortWeight_coprime (P : Finset ℕ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (i : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN (rootShortFactor P f short) i ≠ 0) : i.1.val.2.Coprime short :=
  (rootShortFactor_support P f short _ (actualSharedWeight_main_nonzero hN _ i hi)).2.2

theorem actualSharedCoprimeWeight_coprime (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (i : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN (coprimeWFFactor f short) i ≠ 0) : i.1.val.2.Coprime short := by
  have hf := actualSharedWeight_main_nonzero hN _ i hi
  change (if i.1.val.2.Coprime short then f i.1.val.2 else 0) ≠ 0 at hf
  split_ifs at hf with hc
  · exact hc
  · exact (hf rfl).elim

theorem actualSharedShort_coprime_fixed (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hr : i.1.val.2.Coprime short) : short.Coprime (actualSharedFixedModulus i z) := by
  have hi := Dispersion.actualDensityLabel_good i.1
  let W := preSieveModulus (SieveModel.preCutoff) A.modulus
  have hsW := (hi.2.2.2.2.1.of_dvd_left (dvd_mul_left short i.1.val.2)).of_dvd_right (dvd_mul_right W i.1.val.1)
  have hsa := (hi.2.2.2.2.1.of_dvd_left (dvd_mul_left short i.1.val.2)).of_dvd_right (dvd_mul_left i.1.val.1 W)
  have hsI := (slope_coprime_of_coprime_preSieve A (SieveModel.preCutoff) (e (.inl 0)) hsW).symm
  have hsJ := (hi.2.2.2.2.2.of_dvd_right (dvd_mul_left short i.1.val.2)).symm
  have hfixed : short.Coprime (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))) := by
    simpa only [Dispersion.zeroModeFixedModulus, SieveModel.modulus, W] using hsJ.mul_right (hsI.mul_right hsW)
  have hg := (hsa.mul_right hr.symm).of_dvd_right
    (Nat.gcd_dvd_left (actualSharedComposite i) (actualSharedComposite z))
  exact hfixed.mul_right hg

theorem actualSharedPreSieve_dvd_modulus (i : Dispersion.ActualDensityRoot A e N S T short) :
    preSieveModulus (SieveModel.preCutoff) A.modulus ∣ Dispersion.actualDensityModulus i := by
  unfold Dispersion.actualDensityModulus SieveModel.modulus
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ i.1.val.1) (i.1.val.2 * short)) _

theorem actualSharedLeft_coprime_fixed (i z : Dispersion.ActualDensityRoot A e N S T short) (m : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) : m.Coprime (actualSharedFixedModulus i z) := by
  have hW := hm.of_dvd_right (actualSharedPreSieve_dvd_modulus i)
  have hJ := (slope_coprime_of_coprime_preSieve A (SieveModel.preCutoff) (e (.inl 1)) hW).symm
  exact (hJ.mul_right hm).of_dvd_right (actualSharedFixedModulus_dvd_left i z)

theorem actualSharedComposite_dvd_modulus (i : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedComposite i ∣ Dispersion.actualDensityModulus i := by
  refine ⟨A.primeSlopes (e (.inl 0)) * preSieveModulus (SieveModel.preCutoff) A.modulus * short, ?_⟩
  unfold actualSharedComposite Dispersion.actualDensityModulus SieveModel.modulus
  ring

theorem actualSharedPrimitive_dvd_modulus (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedPrimitive i z ∣ Dispersion.actualDensityModulus i :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (actualSharedComposite_dvd_modulus i)

theorem actualShared_cross_inverse_coprime (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hz : Squarefree (actualSharedComposite z)) (hmn : m.Coprime n) :
    (actualSharedFixedModulus i z *
      (actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z) * n).Coprime
        ((actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * m) := by
  have hVD := actualSharedPrimitive_coprime_fixed_of_squarefree z i hz
  have he : actualSharedFixedModulus z i = actualSharedFixedModulus i z := by
    simp only [actualSharedFixedModulus, actualSharedOverlap, Nat.gcd_comm]
  rw [he] at hVD
  have hDm := (actualSharedLeft_coprime_fixed i z m hm).symm
  have hUV := actualSharedPrimitives_coprime i z
  have hUm := (hm.of_dvd_right (actualSharedPrimitive_dvd_modulus i z)).symm
  have hnV := hn.of_dvd_right (actualSharedPrimitive_dvd_modulus z i)
  have hout := ((hVD.symm.mul_right hDm).mul_left (hUV.mul_right hUm)).mul_left (hnV.mul_right hmn.symm)
  rw [actualSharedPrimitive_factor i z, actualSharedPrimitive_factor z i] at hout
  exact hout

end

end Erdos287.ClassicalDI.SharedShort.Native
