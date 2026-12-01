import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompletedCore
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntervalClassEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase
  actualSharedExpandedClassRow actualSharedExpandedSquaredSource

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedBeyondBVCompletedCore_energy
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (ht : 0 < t) (hℓ : 0 < ℓ)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) :
    ‖actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF i z d dL dR m t ℓ sign r M T Cmin Cmax C
      hw hL hR p x y‖ ^ 2 ≤
      ‖β (d * m)‖ ^ 2 * (actualSharedExpandedClassPeriod i z dL dR : ℝ) ^ 2 *
        (3 + 2 * Real.log qF) *
        ∑ ξ : ZMod qF, intervalFrequencyEnvelope qF (-ξ) *
          (actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ
            (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
            (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re := by
  let I := actualSharedBeyondBVClassInterval hN mainBlock S m t i z
  let Ng := Ns.filter (fun k : ℕ ↦ (I.1 ≤ (k : ℤ) ∧ (k : ℤ) < I.2) ∧ k ≡ m [MOD t])
  let row (ξ : ZMod qF) := actualSharedExpandedClassRow Ng Hs Ns Hs i z dL dR m t ℓ sign
    (fun k : ℕ ↦ (m - k) / t) (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
    (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y)
  let E (ξ : ZMod qF) :=
    (actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ
      (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
      (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re
  let a := typeIISharedTranslatedOuterAmplitude (typeILogWindowSchwartz r hw hL hR)
    (typeILogWindowSchwartz r hw hL hR)
    ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m))
    ((d : ℝ) * M) T Cmin Cmax ((d : ℝ) * C) t m p x y *
    mellinTwistedCoefficient p.1 (fun k : ℕ ↦ β (d * k)) m
  have ha : ‖a‖ ≤ ‖β (d * m)‖ := by
    dsimp only [a]
    rw [norm_mul, mellinTwistedCoefficient_norm]
    exact (mul_le_mul_of_nonneg_right
      (typeIISharedTranslatedOuterAmplitude_norm _ _ (mul_pos (by exact_mod_cast hd) hM)
        hT hCmin hC hCC htT htt _ m p x y) (norm_nonneg _)).trans_eq (one_mul _)
  have hrow (ξ : ZMod qF) : ‖row ξ‖ ^ 2 ≤ (actualSharedExpandedClassPeriod i z dL dR : ℝ) ^ 2 * E ξ :=
    actualSharedExpandedClassRow_cauchy Ng Hs Ns Hs i z dL dR m t ℓ ht hℓ sign (fun k : ℕ ↦ (m - k) / t)
      (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k)))) (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y)
  have hE (ξ : ZMod qF) : 0 ≤ E ξ := actualSharedExpandedSquaredSource_re_nonneg Ns Hs i z dL dR m t ℓ ht hℓ
    (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k)))) (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y)
    (sign * actualSharedIntegerMain A e * t)
  have he := sharedShort_interval_class_energy qF I.1 I.2 a ‖β (d * m)‖
    (actualSharedExpandedClassPeriod i z dL dR : ℝ) ha row E hrow
  unfold actualSharedBeyondBVCompletedCore
  change ‖if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) then
      a * ∑ ξ : ZMod qF, typeIISharedIntervalCoefficient qF I.1 I.2 ξ * row ξ else 0‖ ^ 2 ≤ _
  by_cases hdK : d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i)
  · rw [ite_eq_left hdK]
    exact he
  · rw [ite_eq_right hdK, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    have hq : (1 : ℝ) ≤ qF := by exact_mod_cast NeZero.pos qF
    have hlog : 0 ≤ 3 + 2 * Real.log qF := by have hh := Real.log_nonneg hq; linarith only [hh]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hlog)
      (sum_nonneg fun ξ hξ ↦ mul_nonneg (intervalFrequencyEnvelope_nonneg _) (hE ξ))

end
end Erdos287.PairPrimeMoment
