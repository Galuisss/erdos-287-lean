import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootColumnIntegrable
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteIntegral

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M26 DICutoff.order actualDensityLabels retainedAuxiliaryRoots
  actualDensityModulus actualDensityResidue actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedBeyondBVProfileRowIntegrand actualSharedBeyondBVKernelRow
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualShared_root_box_eq_integral
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (hNs : ∀ k ∈ Ns, k < qF)
    (Ps : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (hPs : ∀ p ∈ Ps,
      p.1.val.1 ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock ∧
      p.2.val.1 ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S) (sign : ℤ) (r : ℕ)
    {M T Cmin Cmax w L R : ℝ}
    (Cs : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1 → ℝ)
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hCs : ∀ p ∈ Ps, Cmin ≤ (d : ℝ) * Cs p ∧ (d : ℝ) * Cs p ≤ Cmax)
    (hts : ∀ t ∈ Ts, T ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * T)
    (U : ℝ) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (row : (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ) :
    (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
      ∑ a, ∑ b, actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs ⟨l.1, a⟩ ⟨l.2, b⟩
        d dL dR m t ℓ sign DICutoff.order r M (Cs l) U hw hL hR) =
    ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
        ((d : ℝ) * M) T Cmin Cmax q.1 q.2.2 : ℂ) *
      ∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
        actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l.1 l.2 d dL dR m t ℓ
          sign r M T Cmin Cmax (Cs l) hw hL hR q.1 q.2.1 q.2.2
      ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)
  let W (q : (ℝ × ℝ) × (ℝ × ℝ)) :=
    typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
      ((d : ℝ) * M) T Cmin Cmax q.1 q.2.2
  let F l m t (q : (ℝ × ℝ) × (ℝ × ℝ)) :=
    (W q : ℂ) * actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l.1 l.2 d dL dR m t ℓ
      sign r M T Cmin Cmax (Cs l) hw hL hR q.1 q.2.1 q.2.2
  have hi (l) (hl : l ∈ Ps) (m : ℕ+) (t : ℕ+) (ht : t ∈ Ts) : Integrable (F l m t) μ :=
    actualSharedCompletedRootColumn_weight_integrable hN mainBlock S f β Ns Hs qF hNs l.1 l.2
      d dL dR m t ℓ hd hS sign r hM hT hCmin (hCs l hl).1 (hCs l hl).2 (hts t ht).1 (hts t ht).2 hw hL hR U
  calc
    _ = ∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, ∫ q, row l m t * F l m t q ∂μ := by
      apply sum_congr rfl
      intro l hl
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro t ht
      rw [actualSharedCompletedRootColumn_eq_integral hN auxBlock mainBlock S f β Ns Hs qF hNs l.1 l.2
        (hPs l hl).1 (hPs l hl).2 d dL dR m t ℓ hd hS sign r hM
        ((mul_pos_iff_of_pos_left (by exact_mod_cast hd : (0 : ℝ) < d)).mp (hCmin.trans_le (hCs l hl).1))
        hT hCmin (hCs l hl).1 (hCs l hl).2 (hts t ht).1 (hts t ht).2 U hw hL hR]
      exact (integral_const_mul (row l m t) (F l m t)).symm
    _ = ∫ q, ∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t * F l m t q ∂μ :=
      sharedShort_triple_sum_integral μ Ps Ms Ts _ (fun l hl m hm t ht ↦ (hi l hl m t ht).const_mul _)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q ↦ by
        simp only [mul_sum]
        apply sum_congr rfl
        intro l hl
        apply sum_congr rfl
        intro m hm
        apply sum_congr rfl
        intro t ht
        dsimp only [F, W]
        ring

end
end Erdos287.PairPrimeMoment
