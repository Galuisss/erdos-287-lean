import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteWeightedBox
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootActiveEnergy

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical
attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  actualSharedLabelSquaredSource actualSharedLabelExpandedClassPeriod actualSharedIntegerMain
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelCompletedEnergy_box_le
    (f : ArithmeticFunction ℂ) (mainBlock S : ℕ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF]
    (Ps : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (sign : ℤ) (p : ℝ × ℝ) (x y : ℝ)
    {Bβ Jmax E : ℝ} (hBβ : 0 ≤ Bβ) (hJmax : 0 ≤ Jmax) (hE : 0 ≤ E)
    (hβ : ∀ m ∈ Ms, ‖β (d * m)‖ ≤ Bβ)
    (hJ : ∀ l ∈ Ps, (actualSharedLabelExpandedClassPeriod l.1 l.2 dL dR : ℝ) ≤ Jmax)
    (hsource : ∀ ξ : ZMod qF,
      (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
        if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
          (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ
            (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
            (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re else 0) ≤ E) :
    (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
      if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
        actualSharedLabelCompletedEnergy β Ns Hs qF l.1 l.2 d dL dR m t ℓ sign p x y else 0) ≤
      Bβ ^ 2 * Jmax ^ 2 * (3 + 2 * Real.log qF) ^ 2 * E := by
  let F (l : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) (m t : ℕ+) (ξ : ZMod qF) : ℝ :=
    if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
      (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ
        (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
        (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re else 0
  let c (l : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) (m : ℕ+) (t : ℕ+) : ℝ := ‖β (d * m)‖ ^ 2 * (actualSharedLabelExpandedClassPeriod l.1 l.2 dL dR : ℝ) ^ 2
  have hlog : 0 ≤ 3 + 2 * Real.log qF := by
    have hq : (1 : ℝ) ≤ qF := by exact_mod_cast NeZero.pos qF
    have hh := Real.log_nonneg hq
    linarith only [hh]
  have hF : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ∀ ξ ∈ (univ : Finset (ZMod qF)), 0 ≤ F l m t ξ := by
    intro l hl m hm t ht ξ hξ
    dsimp only [F]
    split_ifs
    · exact actualSharedLabelSquaredSource_re_nonneg Ns Hs l.1 l.2 dL dR m t ℓ t.pos ℓ.pos _ _ _ _ _
    · exact le_rfl
  have hc : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, c l m t ≤ Bβ ^ 2 * Jmax ^ 2 := by
    intro l hl m hm t ht
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hβ m hm) 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hJ l hl) 2) (sq_nonneg _) (sq_nonneg _)
  have he := sharedShort_triple_weighted_box_le Ps Ms Ts univ (fun ξ : ZMod qF ↦ intervalFrequencyEnvelope qF (-ξ)) c F
    (mul_nonneg (sq_nonneg Bβ) (sq_nonneg Jmax)) hlog hE (fun ξ hξ ↦ intervalFrequencyEnvelope_nonneg _)
    neg_intervalFrequencyEnvelope_l1 hc hF (fun ξ hξ ↦ hsource ξ)
  apply le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro t ht
  by_cases ha : actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2
  · simp only [F, c, ite_eq_left ha, actualSharedLabelCompletedEnergy]
  · simp only [F, c, ite_eq_right ha, mul_zero, sum_const_zero]

end
end Erdos287.PairPrimeMoment
