import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData
import Erdos287.RootDistributionReduction.FiniteGoodPairs

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

theorem sum_pairLabelCarrier_eq_pairs (S T : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ d ∈ pairLabelCarrier S T,
      F (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true))) =
      ∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T, F p.1 p.2 q.1 q.2 := by
  rw [pairLabelCarrier, sum_image twoColumnLabels_injective.injOn, sum_product]
  rfl

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualDensityPairTerm (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) (i j : ActualDensityRoot A e N S T short) : ℂ :=
  actualDensityWeight hN f i * star (actualDensityWeight hN f j) *
    unitDoubleDensity M (actualDensityModulus i) (actualDensityModulus j)
      (actualDensityResidue i) (actualDensityResidue j) V V β β

def actualDensityFamily (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
    actualDensityPairTerm hN f V β M i j

theorem actualDensityLabel_pair_density (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (d₁ d₂ : ActualDensityLabel A e N S T short)
    (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) :
    actualUnitRootPairDensity A e N hN f short d₁.val.1 d₁.val.2 d₂.val.1 d₂.val.2 M V β =
      ∑ a : {a // a ∈ retainedAuxiliaryRoots A e d₁.val.1},
        ∑ b : {b // b ∈ retainedAuxiliaryRoots A e d₂.val.1},
          actualDensityPairTerm hN f V β M ⟨d₁, a⟩ ⟨d₂, b⟩ := by
  classical
  have h₁ := actualDensityLabel_good d₁
  have h₂ := actualDensityLabel_good d₂
  letI : NeZero (d₁.val.2 * short) := ⟨h₁.2.2.2.1.ne'⟩
  letI : NeZero (d₂.val.2 * short) := ⟨h₂.2.2.2.1.ne'⟩
  unfold actualUnitRootPairDensity
  rw [dite_eq_left ⟨h₁, h₂⟩]
  unfold unitRootDensity actualDensityPairTerm actualDensityWeight actualDensityModulus actualDensityResidue
  exact finset_pair_sum_eq_subtype_sum _ _ _

attribute [local irreducible] actualDensityPairTerm actualUnitRootPairDensity

/-- Every literal auxiliary/WF/root label is retained in the finite
zero-mode Gram family, with bad arithmetic labels removed exactly. -/
theorem actualAuxUnitDensity_eq_family (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) :
    actualAuxUnitDensity A e N hN f S T V β short M =
      actualDensityFamily (A := A) (e := e) (N := N) (S := S) (T := T) (short := short) hN f V β M := by
  classical
  let F := fun p q : ℕ × ℕ ↦ actualUnitRootPairDensity A e N hN f short p.1 p.2 q.1 q.2 M V β
  have hg := finite_good_pair_sum (S ×ˢ T)
    (fun p ↦ actualPoissonLabelGood A e N short p.1 p.2) F (by
      intro p hp q hq hn
      simp only [F, actualUnitRootPairDensity, dite_eq_right hn])
  calc
    _ = ∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T, F p q := by
      unfold actualAuxUnitDensity
      exact sum_pairLabelCarrier_eq_pairs S T (fun aux₁ r₁ aux₂ r₂ ↦
        actualUnitRootPairDensity A e N hN f short aux₁ r₁ aux₂ r₂ M V β)
    _ = ∑ d₁ : ActualDensityLabel A e N S T short,
        ∑ d₂ : ActualDensityLabel A e N S T short, F d₁.val d₂.val := hg
    _ = ∑ d₁ : ActualDensityLabel A e N S T short,
        ∑ d₂ : ActualDensityLabel A e N S T short,
          ∑ a : {a // a ∈ retainedAuxiliaryRoots A e d₁.val.1},
            ∑ b : {b // b ∈ retainedAuxiliaryRoots A e d₂.val.1},
              actualDensityPairTerm hN f V β M ⟨d₁, a⟩ ⟨d₂, b⟩ := by
      apply sum_congr rfl
      intro d₁ hd₁
      apply sum_congr rfl
      intro d₂ hd₂
      exact actualDensityLabel_pair_density hN f d₁ d₂ V β M
    _ = _ := by
      unfold actualDensityFamily
      simp only [Fintype.sum_sigma]
      conv_lhs => arg 2; ext d₁; rw [sum_comm]

end

end Erdos287.PairPrimeMoment
