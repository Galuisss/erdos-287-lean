import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompatibleIntegral
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ExpandedIntervalSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ExpandedNativeDictionary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight actualPairCarrierRootWeight
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedStaticPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase
  actualSharedFrozenCommonProfileKernel actualSharedFrozenCommonProfileIntegrand actualSharedExpandedClassRow

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedBeyondBVProfileRowIntegrand_completed
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (ht : 0 < t) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) :
    actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs i z d dL dR m t ℓ sign DICutoff.order r M C hw hL hR
      (p, (x, y)) =
      (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) *
        (if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) then
          (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR)
            (typeILogWindowSchwartz r hw hL hR) ((d : ℝ) * M) T Cmin Cmax p y : ℂ) *
          typeIISharedTranslatedOuterAmplitude (typeILogWindowSchwartz r hw hL hR)
            (typeILogWindowSchwartz r hw hL hR)
            ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m))
            ((d : ℝ) * M) T Cmin Cmax ((d : ℝ) * C) t m p x y *
          mellinTwistedCoefficient p.1 (fun k : ℕ ↦ β (d * k)) m *
          ∑ ξ : ZMod qF, typeIISharedIntervalCoefficient qF
            (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1
            (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2 ξ *
              actualSharedExpandedClassRow
                (Ns.filter (fun k : ℕ ↦
                  ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
                    (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]))
                Hs Ns Hs i z dL dR m t ℓ sign (fun k : ℕ ↦ (m - k) / t)
                (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
                (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y)
          else 0) := by
  have hgap : ∀ k : ℕ, k ∈ Ns.filter (fun k : ℕ ↦
      ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
        (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]) →
      (m : ℤ) - k = (((m - k) / t : ℕ) : ℤ) * t := by
    intro k hk
    have hh := (mem_filter.mp hk).2
    exact (actualSharedBeyondBVClassInterval_gap hN mainBlock S m t i z ht hS k hh.1.2 hh.2).2
  unfold actualSharedBeyondBVProfileRowIntegrand
  apply congrArg ((actualDensityWeight hN f i * star (actualDensityWeight hN f z)) * ·)
  by_cases hdK : d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i)
  · simp only [ite_eq_left hdK]
    exact actualSharedFrozenCommonProfileIntegrand_interval_row qF Ns Hs hNs i z dL dR m t ℓ ht sign
      (fun k : ℕ ↦ (m - k) / t) _ _ hgap r (mul_pos (by exact_mod_cast hd) hM) hT hCmin hC hCC htT htt
      hw hL hR (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) p x y
  · simp only [ite_eq_right hdK]

end
end Erdos287.PairPrimeMoment
