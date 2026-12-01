import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

theorem sharedShortDifferenceQuotient_of_gap (s m n t : ℕ) (hs : 0 < s)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) :
    m ≡ n [MOD s] ∧ sharedShortDifferenceQuotient s m n = t := by
  letI : NeZero s := ⟨hs.ne'⟩
  constructor
  · have hz := congrArg (fun x : ℤ ↦ (x : ZMod s)) hgap
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at hz
    exact (ZMod.natCast_eq_natCast_iff m n s).mp (sub_eq_zero.mp hz)
  · unfold sharedShortDifferenceQuotient
    rw [hgap, Int.mul_ediv_cancel_left _ (by exact_mod_cast hs.ne')]

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedBaseModulus
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedStaticPeriod
  actualSharedStaticExpression actualSharedStaticPairWeight actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem actualSharedStaticGatedExpression_of_gap (i z : ActualDensityRoot A e N S T 1)
    (s m n t : ℕ) (hs : 0 < s) (hm : 0 < m) (hgap : (m : ℤ) - n = (s : ℤ) * t) (h : ℤ) :
    actualSharedStaticGatedExpression i z s m n h =
      if actualSharedFixedBaseGate i z m n then actualSharedStaticExpression i z s m n hm t h else 0 := by
  have he := sharedShortDifferenceQuotient_of_gap s m n t hs hgap
  simp only [actualSharedStaticGatedExpression, dite_eq_left hm, ite_eq_left he.1, he.2]

def actualSharedStaticProfileKernel (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (s : ℕ) (i z : ActualDensityRoot A e N S T 1)
    (m n t : ℕ) (hm : 0 < m) (h : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  if actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 then
    if actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2 then
      if actualSharedFixedBaseGate i z m n then
        (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
          (∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
            actualSharedStaticProfileIntegrand i z s m n t hm h rPhi r M C hw hL hR β β p x v)
            ∂(volume.prod volume))
      else 0
    else 0
  else 0

theorem actualSharedStaticFrequencyKernel_pairProduct_profile
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (s : ℕ) (i z : ActualDensityRoot A e N S T 1)
    (m n t : ℕ) (hs : 0 < s) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) (h : ℤ) (rPhi r : ℕ) {M w L R C U : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hC : 0 < C)
    (hδ : |(actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * M * m)| ≤ 1 / 4)
    (hU : 6 * M / (C * s) ≤ U) (hqs : (actualSharedStaticPeriod i z s : ℝ) = C * s) :
    actualSharedStaticFrequencyKernel P hN f β (pairProductSchwartz rPhi r hM w L R w L R) s i z m n h =
      actualSharedStaticProfileKernel P hN f β s i z m n t hm h rPhi r M C U hw hL hR := by
  have hgapR : (m : ℝ) - n = (t : ℝ) * s := by
    have hh : (m : ℝ) - n = (s : ℝ) * t := by exact_mod_cast hgap
    exact hh.trans (mul_comm _ _)
  have hp := actualSharedStaticExpression_pairProduct_profile i z s m n t hs hm hn ht h rPhi r
    hM hw hL hR hC hδ hU hqs hgapR β β
  unfold actualSharedStaticFrequencyKernel actualSharedStaticProfileKernel
  rw [actualSharedStaticGatedExpression_of_gap i z s m n t hs hm hgap h]
  by_cases hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2
  · by_cases hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2
    · simp only [ite_eq_left hi, ite_eq_left hz]
      by_cases hg : actualSharedFixedBaseGate i z m n
      · simp only [ite_eq_left hg]
        calc
          _ = (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
              (β m * star (β n) * (actualSharedStaticPeriod i z s : ℂ)⁻¹ *
                (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n))
                  ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
                actualSharedStaticExpression i z s m n hm t h) := by ring
          _ = _ := by rw [hp]
      · simp only [ite_eq_right hg, mul_zero]
    · simp only [ite_eq_left hi, ite_eq_right hz]
  · simp only [ite_eq_right hi]

end

end Erdos287.PairPrimeMoment
