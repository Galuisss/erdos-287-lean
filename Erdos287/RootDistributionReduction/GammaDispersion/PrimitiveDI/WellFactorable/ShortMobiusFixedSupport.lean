import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusProduct
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RelaxedCommonPhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualDensityWeight actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedStaticPairWeight_pair_moebius_raw (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B s : ℕ) (i z : ActualDensityRoot A e N Aux WF 1) :
    actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) =
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
        (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
          sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) := by
  have he := finite_pair_gated_weight_factor True True
    ((i.1.val.2 * s, i.1.val.1) ∈ P) ((z.1.val.2 * s, z.1.val.1) ∈ P)
    (actualDensityWeight hN f i) (actualDensityWeight hN f z)
    (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
      sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2))
  rw [actualSharedStaticPairWeight_pair_moebius P hN f B s i z]
  symm
  simpa only [ite_true, true_and, actualSharedStaticPairWeight] using he

theorem actualSharedStaticPairWeight_pair_moebius_fixed (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B s : ℕ) (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2) :
    actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) =
      if s.Coprime (actualSharedFixedModulus i z) then
        (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
          (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
            sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) else 0 := by
  by_cases hs : s.Coprime (actualSharedFixedModulus i z)
  · rw [ite_eq_left hs]
    exact actualSharedStaticPairWeight_pair_moebius_raw P hN f B s i z
  · rw [ite_eq_right hs]
    have hzW : actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i = 0 := by
      by_contra hwi
      have hwi' : actualPairCarrierRootWeight P hN (coprimeWFFactor f s) (actualSharedDynamicRoot i hi) ≠ 0 := by
        simpa only [actualPairCarrierRootWeight_dynamic] using hwi
      have hdi := actualSharedPairWeight_density_ne_zero P hN (coprimeWFFactor f s) (actualSharedDynamicRoot i hi) hwi'
      have hc := actualSharedShort_coprime_fixed (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)
        (actualSharedCoprimeWeight_coprime hN f (actualSharedDynamicRoot i hi) hdi)
      exact hs (by simpa only [actualSharedFixedModulus_dynamic] using hc)
    rw [hzW, zero_mul]

theorem actualSharedStaticRawPhase_fixed_support (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (m n : ℕ) (hm : 0 < m) (h : ℤ) :
    (if s.Coprime (actualSharedFixedModulus i z) then
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
        pairedCRTPhase (actualDensityModulus (actualSharedDynamicRoot i hi))
          (actualDensityModulus (actualSharedDynamicRoot z hz))
          (actualDensityResidue (actualSharedDynamicRoot i hi)) (actualDensityResidue (actualSharedDynamicRoot z hz)) m n h else 0) =
    if s.Coprime (actualSharedFixedModulus i z) then
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
        actualSharedStaticCommonGatedExpression i z s m n hm h else 0 := by
  by_cases hs : s.Coprime (actualSharedFixedModulus i z)
  · simp only [ite_eq_left hs]
    have hs' : s.Coprime (actualSharedFixedModulus (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)) := by
      simpa only [actualSharedFixedModulus_dynamic] using hs
    have he := actualSharedWeightedPhase_eq_common_of_fixed_coprime P hN f
      (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) hs' m n hm h
    simp only [actualPairCarrierRootWeight_dynamic] at he
    exact he.trans (congrArg (fun x : ℂ ↦
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) * x)
      (actualSharedCommonGatedPhase_dynamic_base_of_fixed_coprime i z s hi hz hs m n hm h))
  · simp only [ite_eq_right hs]

end

end Erdos287.PairPrimeMoment
