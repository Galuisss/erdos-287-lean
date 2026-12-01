import Erdos287.RootDistributionReduction.UnitPairPoisson
import Erdos287.RootDistributionReduction.SmoothColumnExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem finite_smooth_row_pairs {α : Type*} (S : Finset α) (F : α → ℕ → ℂ) (M : ℝ) :
    (smoothRowSquare M (fun u ↦ ∑ a ∈ S, F a u) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ u ∈ Icc 0 ⌈5 * M⌉₊,
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) * (F a u * star (F b u)) := by
  classical
  rw [smoothRowSquare, complex_finset_sum]
  simp_rw [Complex.ofReal_mul, complex_norm_sq, star_sum, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro u hu
  rw [DICutoff.schwartzPhi_apply]

def unitRootShortRow {α : Type*} (S : Finset α) (C : α → ℂ)
    (q : ℕ) [NeZero q] (c : α → ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ a ∈ S, C a * unitShortColumn V β q (c a) u

def unitRootPairCutoff {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    unitDoubleCutoffCount M q₁ q₂ (c₁ a) (c₂ b) V₁ V₂ β₁ β₂

/-- Finite dispersion of the literal centered root columns, before any
Poisson or spectral estimate. -/
theorem unitRootPairCutoff_eq_rows {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitRootPairCutoff S T C D M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
        (unitRootShortRow S C q₁ c₁ V₁ β₁ u * star (unitRootShortRow T D q₂ c₂ V₂ β₂ u)) := by
  classical
  simp only [unitRootPairCutoff, unitDoubleCutoffCount, unitRootShortRow,
    star_sum, star_mul, sum_mul_sum, mul_sum, sum_mul]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  ring

theorem unitRootPairCutoff_poisson {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {M : ℝ} (hM : 0 < M)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitRootPairCutoff S T C D M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
        ∑' h : ℤ, unitDoubleRootFrequency M q₁ q₂ (c₁ a) (c₂ b) V₁ V₂ β₁ β₂ h := by
  unfold unitRootPairCutoff
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [unitDoubleCutoffCount_poisson hM _ _ _ _ (hc₁ a ha) (hc₂ b hb)]

end

end Erdos287.PairPrimeMoment
