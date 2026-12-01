import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompatibleKernel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

theorem sharedShort_profile_gated_sum_integral {ι : Type*} (I : Finset ι)
    (g : ι → Prop) [DecidablePred g] (F : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (U : ℝ)
    (hF : ∀ i ∈ I, Integrable (F i) ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))) :
    (∑ i ∈ I, if g i then
      (∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ, F i (p, (x, v))) ∂(volume.prod volume)) else 0) =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        ∑ i ∈ I, if g i then F i (p, (x, v)) else 0) ∂(volume.prod volume) := by
  calc
    _ = ∑ i ∈ I, ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        if g i then F i (p, (x, v)) else 0) ∂(volume.prod volume) := by
      apply sum_congr rfl
      intro i hi
      by_cases hg : g i
      · simp only [ite_eq_left hg]
      · simp only [ite_eq_right hg, integral_zero]
    _ = _ := sharedShort_profile_sum_integral I (fun i q ↦ if g i then F i q else 0) U (by
      intro i hi
      by_cases hg : g i
      · simpa only [ite_eq_left hg] using hF i hi
      · simp only [ite_eq_right hg]
        exact integrable_zero _ _ _)

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight actualPairCarrierRootWeight
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedStaticPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase
  actualSharedFrozenCommonProfileKernel actualSharedFrozenCommonProfileIntegrand

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedBeyondBVProfileRowIntegrand
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (rPhi r : ℕ) (M C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) *
    (if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) then
      ∑ nh ∈ sharedShortCompatibleCarrier
        (Ns.filter (fun k : ℕ ↦
          ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
            (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]))
        Hs (t * ℓ) m,
        if (actualSharedBaseGates i z).gate m nh.1 ∧
            ((m - nh.1) / t).Coprime (actualSharedExpandedClassPeriod i z dL dR) then
          actualSharedFrozenCommonProfileIntegrand i z ((m - nh.1) / t) dL dR m nh.1 t
            (sign * (nh.2 : ℤ)) rPhi r ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
            (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) q.1 q.2.1 q.2.2
        else 0
    else 0)

theorem actualSharedBeyondBVKernelRow_eq_integral
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (d dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (hd : 0 < d) (ht : 0 < t) (hS : 0 < S) (sign : ℤ) (r : ℕ) {M C w L R U : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z d dL dR m t ℓ sign DICutoff.order r M C U hw hL hR =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs i z d dL dR m t ℓ sign DICutoff.order r M C
          hw hL hR (p, (x, v))) ∂(volume.prod volume) := by
  rw [actualSharedBeyondBVKernelRow_eq_compatible hN auxBlock mainBlock S f β Ns Hs i z hi hz
    d dL dR m t ℓ ht hS sign DICutoff.order r M C U hw hL hR]
  unfold actualSharedBeyondBVProfileRowIntegrand
  by_cases hdK : d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i)
  · simp only [ite_eq_left hdK, integral_const_mul]
    apply congrArg ((actualDensityWeight hN f i * star (actualDensityWeight hN f z)) * ·)
    have he := sharedShort_profile_gated_sum_integral
      (sharedShortCompatibleCarrier
        (Ns.filter (fun k : ℕ ↦
          ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
            (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]))
        Hs (t * ℓ) m)
      (fun nh : ℕ × ℕ ↦ (actualSharedBaseGates i z).gate m nh.1 ∧
        ((m - nh.1) / t).Coprime (actualSharedExpandedClassPeriod i z dL dR))
      (fun (nh : ℕ × ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) ↦
        actualSharedFrozenCommonProfileIntegrand i z ((m - nh.1) / t) dL dR m nh.1 t
          (sign * (nh.2 : ℤ)) DICutoff.order r ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
          (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) q.1 q.2.1 q.2.2) U (by
        intro nh hnh
        exact actualSharedFrozenCommonProfileIntegrand_joint_integrable i z ((m - nh.1) / t) dL dR m nh.1 t
          (sign * (nh.2 : ℤ)) r (mul_pos (by exact_mod_cast hd) hM) (mul_pos (by exact_mod_cast hd) hC) ht U hw hL hR
          (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)))
    refine Eq.trans ?_ (he.trans ?_)
    · apply sum_congr rfl
      intro nh hnh
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦ by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v ↦ by
          apply sum_congr rfl
          intro nh hnh
          exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [ite_eq_right hdK, mul_zero, integral_zero]

end
end Erdos287.PairPrimeMoment
