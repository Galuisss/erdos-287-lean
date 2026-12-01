import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFixedSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualDensityWeight actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualPairCarrierRootWeight_pair_moebius (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B : ℕ) (i z : ActualDensityRoot A e N Aux WF s) :
    actualPairCarrierRootWeight P hN (coprimeWFFactor f s) i *
        star (actualPairCarrierRootWeight P hN (coprimeWFFactor f s) z) =
      if s.Coprime (actualSharedFixedModulus i z) then
        (actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z)) *
          (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
            sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) else 0 := by
  let i₀ := actualSharedStaticRoot i
  let z₀ := actualSharedStaticRoot z
  have hi : actualPoissonLabelGood A e N s i₀.1.val.1 i₀.1.val.2 := actualDensityLabel_good i.1
  have hz : actualPoissonLabelGood A e N s z₀.1.val.1 z₀.1.val.2 := actualDensityLabel_good z.1
  have hei : actualSharedDynamicRoot i₀ hi = i := by cases i; rfl
  have hez : actualSharedDynamicRoot z₀ hz = z := by cases z; rfl
  have he := actualSharedStaticPairWeight_pair_moebius_fixed P hN f B s i₀ z₀ hi hz
  rw [← actualPairCarrierRootWeight_dynamic P hN (coprimeWFFactor f s) i₀ hi,
    ← actualPairCarrierRootWeight_dynamic P hN (coprimeWFFactor f s) z₀ hz,
    ← actualPairCarrierRootWeight_dynamic P hN f i₀ hi,
    ← actualPairCarrierRootWeight_dynamic P hN f z₀ hz,
    ← actualSharedFixedModulus_dynamic i₀ z₀ hi hz] at he
  rw [hei, hez] at he
  exact he

end
end Erdos287.PairPrimeMoment
