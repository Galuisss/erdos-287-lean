import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonGated
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSums
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedStaticPeriod
  actualDensityWeight actualPairCarrierRootWeight actualSharedStaticCommonGatedExpression

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedStaticCommonFrequencyKernel (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s : ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1) (m n : ℕ) (h : ℤ) : ℂ :=
  if actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 then
    if actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2 then
      if hm : 0 < m then
        actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
          star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) *
          (β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
            (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
            actualSharedStaticCommonGatedExpression i z s m n hm h))
      else 0
    else 0
  else 0

theorem actualSharedCommonReciprocalFrequency_eq_static (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ)
    (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (h : ℤ) :
    actualSharedCommonReciprocalFrequency (A := A) (e := e) (Aux := Aux) (WF := WF) (s := s)
      P hN (coprimeWFFactor f s) V β mask ψ h =
      ∑ i : ActualDensityRoot A e N Aux WF 1, ∑ z : ActualDensityRoot A e N Aux WF 1,
        ∑ m ∈ V, ∑ n ∈ V, if mask m n then
          actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z m n h else 0 := by
  unfold actualSharedCommonReciprocalFrequency finiteUnitCarrierReciprocalFrequency
  rw [sum_actualDensityRoot_pair_static s]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hgi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2
  · by_cases hgz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2
    · simp only [dif_pos hgi, dif_pos hgz, actualPairCarrierRootWeight_dynamic,
        actualSharedPair_period_dynamic, mul_sum]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      by_cases hmask : mask m n
      · simp only [ite_eq_left hmask, actualSharedStaticCommonFrequencyKernel,
          ite_eq_left hgi, ite_eq_left hgz, dite_eq_left (hV m hm)]
        have he := actualSharedWeightedCommonGated_dynamic_base P hN f i z s hgi hgz m n (hV m hm) h
        calc
          _ = (β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
              (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)))) *
              ((actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
                star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z)) *
                  actualSharedCommonGatedPhase (actualSharedDynamicRoot i hgi) (actualSharedDynamicRoot z hgz) m n h) := by ring
          _ = _ := by rw [he]; ring
      · simp only [ite_eq_right hmask, mul_zero]
    · simp only [dif_pos hgi, dif_neg hgz, actualSharedStaticCommonFrequencyKernel,
        ite_eq_left hgi, ite_eq_right hgz, ite_self, sum_const_zero]
  · simp only [dif_neg hgi, actualSharedStaticCommonFrequencyKernel, ite_eq_right hgi, ite_self, sum_const_zero]

theorem actualSharedStaticCommonFrequency_eq_gcd_triples (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s : ℕ) (i z : ActualDensityRoot A e N Aux WF 1)
    (V : Finset ℕ) (mask : ℕ → ℕ → Prop) (h : ℤ) :
    (∑ m ∈ V, ∑ n ∈ V, if mask m n then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z m n h else 0) =
      ∑ p ∈ sharedCommonTripleCarrier (V ×ˢ V),
        if mask (p.1 * p.2.1) (p.1 * p.2.2) then
          actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z (p.1 * p.2.1) (p.1 * p.2.2) h else 0 := by
  trans ∑ p ∈ V ×ˢ V,
    if mask p.1 p.2 then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0
  · exact (sum_product V V (fun p : ℕ × ℕ ↦
      if mask p.1 p.2 then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0)).symm
  · exact sharedCommonTriple_sum (V ×ˢ V) (fun p : ℕ × ℕ ↦
      if mask p.1 p.2 then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0)

theorem actualPairCarrierSquareFrequency_coprimeWF_static_gcd (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierTermFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
      (true, true) P hN (coprimeWFFactor f s) rPhi r hM w L R V β h =
      ∑ i : ActualDensityRoot A e N Aux WF 1, ∑ z : ActualDensityRoot A e N Aux WF 1,
        ∑ p ∈ sharedCommonTripleCarrier (V ×ˢ V),
          actualSharedStaticCommonFrequencyKernel P hN f β (pairProductSchwartz rPhi r hM w L R w L R)
            s i z (p.1 * p.2.1) (p.1 * p.2.2) h := by
  rw [actualPairCarrierSquareFrequency_coprimeWF_common P hN f rPhi r hM w L R V hV β h,
    actualSharedCommonReciprocalFrequency_eq_static P hN f s V hV β]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  simpa only [ite_true] using actualSharedStaticCommonFrequency_eq_gcd_triples P hN f β
    (pairProductSchwartz rPhi r hM w L R w L R) s i z V (fun _ _ ↦ True) h

end

end Erdos287.PairPrimeMoment
