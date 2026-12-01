import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ProfileFubini

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedStaticPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedFrozenCommonProfileIntegrand_joint_integrable
    (i z : ActualDensityRoot A e N Aux WF 1) (s dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (r : ℕ) {M C w L R : ℝ}
    (hM : 0 < M) (hC : 0 < C) (ht : 0 < t) (U : ℝ)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (β γ : ℕ → ℂ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h DICutoff.order r M C hw hL hR β γ q.1 q.2.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedFrozenCommonProfileIntegrand
  exact sharedWFFullProfileIntegrand_joint_integrable (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m n (A.primeSlopes (e (.inl 1))) t
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) h r hM hC ht U hw hL hR β γ

def actualSharedFrozenCommonProfileSummand
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (rPhi r : ℕ) (M C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) *
    (if (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧
      s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
      actualSharedFixedBaseGate i z m n then
        actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h rPhi r
          ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
          (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) q.1 q.2.1 q.2.2
      else 0)

theorem actualSharedFrozenCommonProfileSummand_integrable
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (r : ℕ) {M C w L R : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hd : 0 < d) (ht : 0 < t) (U : ℝ)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Integrable (actualSharedFrozenCommonProfileSummand P hN f β i z s d dL dR m n t h DICutoff.order r M C hw hL hR)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi := actualSharedFrozenCommonProfileIntegrand_joint_integrable i z s dL dR m n t h r
    (mul_pos hdR hM) (mul_pos hdR hC) ht U hw hL hR (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k))
  unfold actualSharedFrozenCommonProfileSummand
  split_ifs
  · exact hi.const_mul _
  · simp only [mul_zero]
    exact integrable_zero _ _ _

theorem actualSharedFrozenCommonProfileKernel_eq_integral
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m n t h rPhi r M C U hw hL hR =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        actualSharedFrozenCommonProfileSummand P hN f β i z s d dL dR m n t h rPhi r M C hw hL hR
          (p, (x, v))) ∂(volume.prod volume) := by
  rw [actualSharedFrozenCommonProfileKernel_eq_density]
  unfold actualSharedFrozenCommonProfileSummand
  split_ifs
  · simp only [integral_const_mul]
  · simp only [mul_zero, integral_zero]

end
end Erdos287.PairPrimeMoment
