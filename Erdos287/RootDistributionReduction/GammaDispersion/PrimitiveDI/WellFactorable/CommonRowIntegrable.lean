import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompatibleIntegral

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order actualDensityLabels retainedAuxiliaryRoots
  actualDensityModulus actualDensityResidue actualDensityWeight actualSharedFixedModulus actualSharedBaseModulus
  actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedExpandedClassPeriod
  actualSharedFrozenCommonProfileIntegrand

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedBeyondBVProfileRowIntegrand_joint_integrable
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (Ns Hs : Finset ℕ) (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (ht : 0 < t) (sign : ℤ) (r : ℕ)
    {M C w L R : ℝ} (hM : 0 < M) (hC : 0 < C) (U : ℝ) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Integrable (actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs i z d dL dR m t ℓ sign DICutoff.order r M C hw hL hR)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold actualSharedBeyondBVProfileRowIntegrand
  by_cases hdK : d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i)
  · simp only [ite_eq_left hdK]
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro nh hnh
    by_cases hg : (actualSharedBaseGates i z).gate m nh.1 ∧ ((m - nh.1) / t).Coprime (actualSharedExpandedClassPeriod i z dL dR)
    · simp only [ite_eq_left hg]
      exact actualSharedFrozenCommonProfileIntegrand_joint_integrable i z ((m - nh.1) / t) dL dR m nh.1 t
        (sign * (nh.2 : ℤ)) r (mul_pos hdR hM) (mul_pos hdR hC) ht U hw hL hR
        (fun k ↦ β (d * k)) (fun k ↦ β (d * k))
    · simp only [ite_eq_right hg]
      exact integrable_zero _ _ _
  · simp only [ite_eq_right hdK, mul_zero]
    exact integrable_zero _ _ _

end
end Erdos287.PairPrimeMoment
