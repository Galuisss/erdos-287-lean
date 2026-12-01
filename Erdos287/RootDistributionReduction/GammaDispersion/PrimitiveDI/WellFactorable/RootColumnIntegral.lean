import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonRowIntegrable
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GlobalRootCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order actualDensityLabels retainedAuxiliaryRoots
  actualDensityModulus actualDensityResidue actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedBeyondBVProfileRowIntegrand actualSharedBeyondBVKernelRow

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedCompletedRootColumn_profile_point
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (l z : ActualDensityLabel A e N Aux WF 1) (d : ℕ) (dL dR m t ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (p : ℝ × ℝ) (x y : ℝ) :
    (∑ a, ∑ b, actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩
      d dL dR m t ℓ sign DICutoff.order r M C hw hL hR (p, (x, y))) =
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
        ((d : ℝ) * M) T Cmin Cmax p y : ℂ) *
      actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l z d dL dR m t ℓ sign r M T Cmin Cmax C hw hL hR p x y := by
  simp only [actualSharedCompletedRootColumn, mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [actualSharedBeyondBVProfileRowIntegrand_weight_core hN mainBlock S f β Ns Hs qF hNs ⟨l, a⟩ ⟨z, b⟩
    d dL dR m t ℓ hd t.pos hS sign r hM hT hCmin hC hCC htT htt hw hL hR]
  ring

theorem actualSharedCompletedRootColumn_eq_integral
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (l z : ActualDensityLabel A e N Aux WF 1)
    (hl : l.val.1 ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hz : z.val.1 ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (d : ℕ) (dL dR m t ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S) (sign : ℤ) (r : ℕ)
    {M T Cmin Cmax C w L R : ℝ} (hM : 0 < M) (hC₀ : 0 < C) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T) (U : ℝ) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ a, ∑ b, actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩
      d dL dR m t ℓ sign DICutoff.order r M C U hw hL hR) =
    ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
        ((d : ℝ) * M) T Cmin Cmax q.1 q.2.2 : ℂ) *
      actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l z d dL dR m t ℓ sign r M T Cmin Cmax C hw hL hR q.1 q.2.1 q.2.2
      ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)
  let F (a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1})
      (b : {b : ℕ // b ∈ retainedAuxiliaryRoots A e z.val.1}) (q : (ℝ × ℝ) × (ℝ × ℝ)) :=
    actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩
      d dL dR m t ℓ sign DICutoff.order r M C hw hL hR q
  have hi (a b) : Integrable (F a b) μ := actualSharedBeyondBVProfileRowIntegrand_joint_integrable hN mainBlock S f β Ns Hs
    ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ hd t.pos sign r hM hC₀ U hw hL hR
  calc
    _ = ∑ a, ∑ b, ∫ q, F a b q ∂μ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      rw [actualSharedBeyondBVKernelRow_eq_integral hN auxBlock mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩ hl hz
        d dL dR m t ℓ hd t.pos hS sign r hM hC₀ hw hL hR]
      exact (sharedShort_profile_integral_eq_product (F a b) U (hi a b)).symm
    _ = ∫ q, ∑ a, ∑ b, F a b q ∂μ := by
      calc
        _ = ∑ a, ∫ q, ∑ b, F a b q ∂μ := by
          apply sum_congr rfl
          intro a ha
          exact (integral_finset_sum univ (fun b hb ↦ hi a b)).symm
        _ = _ := (integral_finset_sum univ (fun a ha ↦ integrable_finset_sum univ (fun b hb ↦ hi a b))).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q ↦ actualSharedCompletedRootColumn_profile_point hN mainBlock S f β Ns Hs qF hNs l z
        d dL dR m t ℓ hd hS sign r hM hT hCmin hC hCC htT htt hw hL hR q.1 q.2.1 q.2.2

end
end Erdos287.PairPrimeMoment
