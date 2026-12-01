import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootBoxIntegral
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GlobalProfileIntegral

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M26 DICutoff.order actualDensityLabels retainedAuxiliaryRoots
  actualDensityModulus actualDensityResidue actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedBeyondBVProfileRowIntegrand actualSharedBeyondBVKernelRow
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualShared_root_box_integral_cauchy_M26
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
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
    (row : (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ)
    (hrow : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖row l m t‖ ≤ 1)
    (hCmax : 0 < Cmax) (hratio : Cmax ≤ 16 * Cmin) (hU : 0 ≤ U)
    {B : ℝ} (hB : 0 ≤ B)
    (henergy : ∀ p : ℝ × ℝ, ∀ x y : ℝ,
      (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
        if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
          actualSharedLabelCompletedEnergy β Ns Hs qF l.1 l.2 d dL dR m t ℓ sign p x y else 0) ≤ B) :
    ‖(∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
      ∑ a, ∑ b, actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs ⟨l.1, a⟩ ⟨l.2, b⟩
        d dL dR m t ℓ sign DICutoff.order r M (Cs l) U hw hL hR)‖ ^ 2 ≤
      (U * typeIISharedMellinMass (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)) ^ 2 *
        (Ps.card : ℝ) * Ms.card * Ts.card * N ^ (8 * DITail.omega) * B := by
  rw [actualShared_root_box_eq_integral hN auxBlock mainBlock S f β Ns Hs qF hNs Ps hPs Ms Ts
    d dL dR ℓ hd hS sign r Cs hM hT hCmin hCs hts U hw hL hR row]
  apply sharedShort_profile_global_cauchy Ps Ms Ts _ _ (mul_pos (by exact_mod_cast hd) hM)
    hT hCmin hCmax hratio hU (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _) hB
    (fun l m t q ↦ row l m t) _ _ (fun q ↦ hrow) _ (fun q ↦ henergy q.1 q.2.1 q.2.2)
  intro q l hl m hm t ht
  exact actualShared_label_active_core_energy_M26 hN auxBlock mainBlock S f f hf hf hAux hWF β Ns Hs qF l.1 l.2
    (hPs l hl).1 (hPs l hl).2 d dL dR m t ℓ hd t.pos ℓ.pos hS sign r hM hT hCmin
    (hCs l hl).1 (hCs l hl).2 (hts t ht).1 (hts t ht).2 hw hL hR q.1 q.2.1 q.2.2

end
end Erdos287.PairPrimeMoment
