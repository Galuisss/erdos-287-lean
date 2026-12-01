import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedClassPeriod actualSharedExpandedClassPeriod actualSharedStaticPeriod
  actualSharedIntegerMain

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedStaticPairWeight_gated_factor (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (i z : ActualDensityRoot A e N Aux WF 1) (gate : Prop) [Decidable gate] (K : ℂ) :
    (if gate then actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z) * K else 0) =
      actualDensityWeight hN f i * star (actualDensityWeight hN f z) *
        (if (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧ gate then K else 0) := by
  by_cases hg : gate
  · have he := finite_pair_gated_weight_factor True True
      ((i.1.val.2 * s, i.1.val.1) ∈ P) ((z.1.val.2 * s, z.1.val.1) ∈ P)
      (actualDensityWeight hN f i) (actualDensityWeight hN f z) K
    simpa only [ite_eq_left hg, hg, and_true, true_and, ite_true, actualSharedStaticPairWeight] using he
  · have hbad : ¬((i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧ gate) :=
      fun hh ↦ hg hh.2.2
    simp only [ite_eq_right hg, ite_eq_right hbad, mul_zero]

theorem actualSharedFrozenCommonProfileKernel_eq_density (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m n t h rPhi r M C U hw hL hR =
      actualDensityWeight hN f i * star (actualDensityWeight hN f z) *
        (if (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧
          s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
          d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
          actualSharedFixedBaseGate i z m n then
          (∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
            actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h rPhi r
              ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
              (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) p x v) ∂(volume.prod volume))
        else 0) := by
  unfold actualSharedFrozenCommonProfileKernel
  exact actualSharedStaticPairWeight_gated_factor P hN f s i z _ _

end
end Erdos287.PairPrimeMoment
