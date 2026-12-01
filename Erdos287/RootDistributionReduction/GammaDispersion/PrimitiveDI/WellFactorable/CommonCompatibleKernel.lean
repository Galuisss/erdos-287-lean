import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BeyondBVCompatibleRow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonProfileIntegrable

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

theorem finite_three_gate_sum {ι : Type*} (I : Finset ι) (p q r : ι → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] (a : ℂ) (F : ι → ℂ) :
    (∑ i ∈ I, if p i then a * (if q i ∧ r i then F i else 0) else 0) =
      a * ∑ i ∈ I.filter (fun i ↦ p i ∧ q i), if r i then F i else 0 := by
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases hp : p i <;> by_cases hq : q i <;> by_cases hr : r i <;>
    simp only [hp, hq, hr, true_and, false_and, and_true, and_false, ite_true, ite_false, mul_zero]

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

def actualSharedBeyondBVKernelRow
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  ∑ nh ∈ Ns ×ˢ Hs,
    if nh.1 < m ∧ t ∣ m - nh.1 ∧ (m - nh.1) / t ∈ Finset.Ico S (2 * S) ∧ ℓ ∣ (m - nh.1) / t then
      actualSharedFrozenCommonProfileKernel (typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock)
        hN f β i z ((m - nh.1) / t) d dL dR m nh.1 t (sign * (nh.2 : ℤ)) rPhi r M C U hw hL hR
    else 0

theorem actualSharedBeyondBVKernelRow_eq_compatible
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (d dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hS : 0 < S)
    (sign : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z d dL dR m t ℓ sign rPhi r M C U hw hL hR =
      if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) then
        (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) *
          ∑ nh ∈ sharedShortCompatibleCarrier
            (Ns.filter (fun k : ℕ ↦
              ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
                (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]))
            Hs (t * ℓ) m,
            if (actualSharedBaseGates i z).gate m nh.1 ∧
                ((m - nh.1) / t).Coprime (actualSharedExpandedClassPeriod i z dL dR) then
              (∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
                actualSharedFrozenCommonProfileIntegrand i z ((m - nh.1) / t) dL dR m nh.1 t
                  (sign * (nh.2 : ℤ)) rPhi r ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
                  (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) p x v) ∂(volume.prod volume))
            else 0
      else 0 := by
  let P := typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock
  let p (nh : ℕ × ℕ) := nh.1 < m ∧ t ∣ m - nh.1 ∧ (m - nh.1) / t ∈ Finset.Ico S (2 * S) ∧ ℓ ∣ (m - nh.1) / t
  let q (nh : ℕ × ℕ) := (i.1.val.2 * ((m - nh.1) / t), i.1.val.1) ∈ P ∧
    (z.1.val.2 * ((m - nh.1) / t), z.1.val.1) ∈ P
  let g (nh : ℕ × ℕ) := ((m - nh.1) / t).Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
    d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
    actualSharedFixedBaseGate i z m nh.1
  let F (nh : ℕ × ℕ) := ∫ a : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
    actualSharedFrozenCommonProfileIntegrand i z ((m - nh.1) / t) dL dR m nh.1 t
      (sign * (nh.2 : ℤ)) rPhi r ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
      (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) a x v) ∂(volume.prod volume)
  let Ng := Ns.filter (fun k : ℕ ↦
    ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
      (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t])
  have hcar : (Ns ×ˢ Hs).filter (fun nh ↦ p nh ∧ q nh) = sharedShortCompatibleCarrier Ng Hs (t * ℓ) m := by
    rw [← actualSharedBeyondBVCompatibleCarrier_eq hN auxBlock mainBlock S m t ℓ i z hi hz ht hS Ns Hs]
    ext nh
    simp only [mem_filter]
    dsimp only [p, q, P]
    tauto
  have he : actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs i z d dL dR m t ℓ sign rPhi r M C U hw hL hR =
      (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) *
        ∑ nh ∈ sharedShortCompatibleCarrier Ng Hs (t * ℓ) m, if g nh then F nh else 0 := by
    calc
      _ = ∑ nh ∈ Ns ×ˢ Hs, if p nh then
          (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) * (if q nh ∧ g nh then F nh else 0) else 0 := by
        apply sum_congr rfl
        intro nh hnh
        apply ite_congr rfl
        · intro hp
          rw [actualSharedFrozenCommonProfileKernel_eq_density]
          apply congrArg ((actualDensityWeight hN f i * star (actualDensityWeight hN f z)) * ·)
          apply ite_cond_congr
          apply propext
          dsimp only [q, g, P]
          tauto
        · intro hp
          rfl
      _ = _ := by rw [finite_three_gate_sum, hcar]
  rw [he]
  by_cases hd : d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i)
  · rw [ite_eq_left hd]
    apply congrArg ((actualDensityWeight hN f i * star (actualDensityWeight hN f z)) * ·)
    apply sum_congr rfl
    intro nh hnh
    apply ite_cond_congr
    apply propext
    dsimp only [g]
    rw [actualSharedFixedBaseGate_eq]
    tauto
  · rw [ite_eq_right hd]
    have hzero : ∀ nh : ℕ × ℕ, ¬g nh := fun nh hh ↦ hd hh.2.1
    simp only [ite_eq_right (hzero _), sum_const_zero, mul_zero]

end
end Erdos287.PairPrimeMoment
