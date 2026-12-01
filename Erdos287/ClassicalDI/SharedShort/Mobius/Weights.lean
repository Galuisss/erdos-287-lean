import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusFixedSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFrequency

namespace Erdos287.ClassicalDI.SharedShort.Mobius

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  Native.actualSharedFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualPairCarrierRootWeight_pair_moebius (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF s) :
    actualPairCarrierRootWeight P hN (coprimeWFFactor f s) i *
        star (actualPairCarrierRootWeight P hN (coprimeWFFactor f s) z) =
      if s.Coprime (Native.actualSharedFixedModulus i z) then
        (actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z)) *
          (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
            sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) else 0 := by
  let i₀ := Native.actualSharedStaticRoot i
  let z₀ := Native.actualSharedStaticRoot z
  have hi : Dispersion.poissonLabelGood A e N s i₀.1.val.1 i₀.1.val.2 := Dispersion.actualDensityLabel_good i.1
  have hz : Dispersion.poissonLabelGood A e N s z₀.1.val.1 z₀.1.val.2 := Dispersion.actualDensityLabel_good z.1
  have hei : Native.actualSharedDynamicRoot i₀ hi = i := by cases i; rfl
  have hez : Native.actualSharedDynamicRoot z₀ hz = z := by cases z; rfl
  have he := Native.actualSharedStaticPairWeight_pair_moebius_fixed P hN f B s i₀ z₀ hi hz
  rw [← Native.actualPairCarrierRootWeight_dynamic P hN (coprimeWFFactor f s) i₀ hi,
    ← Native.actualPairCarrierRootWeight_dynamic P hN (coprimeWFFactor f s) z₀ hz,
    ← Native.actualPairCarrierRootWeight_dynamic P hN f i₀ hi,
    ← Native.actualPairCarrierRootWeight_dynamic P hN f z₀ hz,
    ← Native.actualSharedFixedModulus_dynamic i₀ z₀ hi hz] at he
  rw [hei, hez] at he
  exact he

end
end Erdos287.ClassicalDI.SharedShort.Mobius
