import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GlobalFiniteCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootActiveEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order actualDensityLabels retainedAuxiliaryRoots
  sieveMarkedCoefficients retainedLabelCarrier actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedLabelCompletedEnergy

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedCompletedRootColumn
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f g : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (l z : ActualDensityLabel A e N Aux WF 1) (d : ℕ) (dL dR m t ℓ : ℕ+)
    (sign : ℤ) (r : ℕ) (M T Cmin Cmax C : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) : ℂ :=
  ∑ a, ∑ b, (actualDensityWeight hN f ⟨l, a⟩ * star (actualDensityWeight hN g ⟨z, b⟩)) *
    actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ sign r M T Cmin Cmax C
      hw hL hR p x y

theorem actualShared_completed_root_box_cauchy_M26
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (Ps : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (hPs : ∀ p ∈ Ps,
      p.1.val.1 ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock ∧
      p.2.val.1 ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax w L R : ℝ}
    (Cs : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1 → ℝ)
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hCs : ∀ p ∈ Ps, Cmin ≤ (d : ℝ) * Cs p ∧ (d : ℝ) * Cs p ≤ Cmax)
    (hts : ∀ t ∈ Ts, T ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ)
    (row : (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ)
    (hrow : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖row l m t‖ ≤ 1) :
    ‖∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
      actualSharedCompletedRootColumn hN mainBlock S f g β Ns Hs qF l.1 l.2 d dL dR m t ℓ
        sign r M T Cmin Cmax (Cs l) hw hL hR p x y‖ ^ 2 ≤
      (Ps.card : ℝ) * Ms.card * Ts.card * N ^ (8 * DITail.omega) *
        ∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
          if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel g mainBlock S l.2 then
            actualSharedLabelCompletedEnergy β Ns Hs qF l.1 l.2 d dL dR m t ℓ sign p x y else 0 := by
  apply sharedShort_triple_finite_cauchy Ps Ms Ts row _ _ (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _) hrow
  intro l hl m hm t ht
  exact actualShared_label_active_core_energy_M26 hN auxBlock mainBlock S f g hf hg hAux hWF β Ns Hs qF l.1 l.2
    (hPs l hl).1 (hPs l hl).2 d dL dR m t ℓ hd t.pos ℓ.pos hS sign r hM hT hCmin
    (hCs l hl).1 (hCs l hl).2 (hts t ht).1 (hts t ht).2 hw hL hR p x y

end
end Erdos287.PairPrimeMoment
