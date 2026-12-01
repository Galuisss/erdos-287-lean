import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonFullProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedClassPeriod actualSharedExpandedClassPeriod actualSharedStaticPeriod
  actualSharedStaticPairWeight actualSharedIntegerMain

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedFrozenCommonProfileKernel (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  if s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
      actualSharedFixedBaseGate i z m n then
    (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
      (∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h rPhi r
          ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
          (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) p x v) ∂(volume.prod volume))
  else 0

theorem actualSharedStaticRawCommonFrequencyKernel_pairProduct_profile
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (i z : ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hs : 0 < s) (hd : 0 < d) (hn : 0 < n) (ht : 0 < t)
    (hdL : dL = sharedCommonLeft d m) (hdR : dR = sharedCommonRight d m) (hmn : m.Coprime n)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) (h : ℤ) (rPhi r : ℕ) {M w L R C U : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hC : 0 < C)
    (hδ : |(actualSharedIntegerMain A e : ℝ) /
      ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m)| ≤ 1 / 4)
    (hU : 6 * M / (C * s) ≤ U) (hqs : (actualSharedStaticPeriod i z s : ℝ) = C * s) :
    actualSharedStaticRawCommonFrequencyKernel P hN f β
      (pairProductSchwartz rPhi r hM w L R w L R) s i z (d * m) (d * n) h =
      actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m n t h rPhi r M C U hw hL hR := by
  have hdLR : d = dL * dR := by rw [hdL, hdR]; exact (sharedCommonLeft_mul_right d m hd.ne').symm
  have hsupp := actualSharedCommonKernel_support i z s d dL dR hdLR
  have he :
      (actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 ∧
        actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2 ∧
        s.Coprime (actualSharedFixedModulus i z) ∧
        (d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
          actualSharedFixedBaseGate i z m n)) ↔
        s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
          d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
          actualSharedFixedBaseGate i z m n := by
    constructor
    · rintro ⟨hi, hz, hsD, hdK, hb⟩
      obtain ⟨_, hsE, hdK'⟩ := hsupp.mp ⟨hi, hz, hsD, hdK⟩
      exact ⟨hsE, hdK', hb⟩
    · rintro ⟨hsE, hdK, hb⟩
      obtain ⟨hi, hz, hsD, hdK'⟩ := hsupp.mpr ⟨hs, hsE, hdK⟩
      exact ⟨hi, hz, hsD, hdK', hb⟩
  have hgapR : (m : ℝ) - n = (t : ℝ) * s := by
    have hh : (m : ℝ) - n = (s : ℝ) * t := by exact_mod_cast hgap
    exact hh.trans (mul_comm _ _)
  have hp := actualSharedFrozenCommon_pairProduct_profile i z s d dL dR m n t hs hd hdLR ht hn h rPhi r
    hM hw hL hR hC hδ hU hqs hgapR β β
  unfold actualSharedStaticRawCommonFrequencyKernel actualSharedFrozenCommonProfileKernel
  simp only [dite_eq_left (Nat.mul_pos hd (NeZero.pos m))]
  rw [actualSharedStaticCommonGatedExpression_of_common_gap i z s d dL dR m n t hd hs hdL hdR hmn hgap h]
  simp only [mul_ite, mul_zero]
  have hg := finite_four_gate_weight
    (actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (s.Coprime (actualSharedFixedModulus i z))
    (d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
      actualSharedFixedBaseGate i z m n)
    (s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
      actualSharedFixedBaseGate i z m n)
    (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z))
    (β (d * m) * star (β (d * n)) * (actualSharedStaticPeriod i z s : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R (d * m) (d * n)))
        ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
      actualSharedFrozenCommonExpression i z s dL dR m n t h) he
  simp only [mul_ite, mul_zero] at hg
  rw [← hp]
  refine Eq.trans ?_ hg
  split_ifs <;> ring

end
end Erdos287.PairPrimeMoment
