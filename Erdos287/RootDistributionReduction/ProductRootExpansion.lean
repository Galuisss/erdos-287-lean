import Erdos287.RootDistributionReduction.ProductRootPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem finite_product_gate_expansion {α β γ : Type*} (S : Finset α) (T : Finset β) (U : Finset γ)
    (C : α → ℂ) (D : β → ℂ) (φ : γ → ℂ) (P : α → γ → Prop) (Q : β → γ → Prop)
    [∀ a u, Decidable (P a u)] [∀ b u, Decidable (Q b u)] :
    (∑ u ∈ U, φ u * ((∑ a ∈ S, C a * (if P a u then 1 else 0)) *
      star (∑ b ∈ T, D b * (if Q b u then 1 else 0)))) =
      ∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * (∑ u ∈ U, if P a u ∧ Q b u then φ u else 0) := by
  classical
  simp_rw [star_sum, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro u hu
  by_cases hP : P a u <;> by_cases hQ : Q b u <;>
    simp only [hP, hQ, and_self, false_and, and_false, ite_true, ite_false, mul_one, mul_zero,
      star_zero, zero_mul] <;> ring

def productRootPairCount {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (M : ℝ) (q₁ q₂ : ℕ) (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * productRootCutoffCount M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂

def productRootPairTruncation {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) *
    ∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
      productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ h

/-- Exact finite expansion of the two independently weighted canonical columns. -/
theorem productRootPairCount_finite {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {M : ℝ} (hM : 0 < M)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ)
    (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂) :
    productRootPairCount S T C D M q₁ q₂ c₁ c₂ v₁ v₂ =
      ∑ u ∈ Icc (0 : ℤ) ⌈5 * M⌉, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
        ((∑ a ∈ S, C a * (if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ a : ZMod q₁) then 1 else 0)) *
          star (∑ b ∈ T, D b * (if (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ b : ZMod q₂) then 1 else 0))) := by
  classical
  rw [finite_product_gate_expansion]
  unfold productRootPairCount
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [productRootCutoffCount_finite hM q₁ q₂ _ _ v₁ v₂ (hc₁ a ha) (hc₂ b hb)]

attribute [local irreducible] sieveDimension M26

theorem productRootPair_tail_M26 {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ)
    (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂) :
    ‖productRootPairCount S T C D M q₁ q₂ c₁ c₂ v₁ v₂ -
      productRootPairTruncation S T C D N M q₁ q₂ c₁ c₂ v₁ v₂‖ ≤
      (∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖) * N ^ (-90 : ℝ) := by
  classical
  have heq : productRootPairCount S T C D M q₁ q₂ c₁ c₂ v₁ v₂ -
      productRootPairTruncation S T C D N M q₁ q₂ c₁ c₂ v₁ v₂ =
      ∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) *
        (productRootCutoffCount M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ -
          ∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
            productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ h) := by
    simp only [productRootPairCount, productRootPairTruncation, mul_sub, sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, ‖(C a * star (D b)) *
        (productRootCutoffCount M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ -
          ∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
            productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ h)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun a ha ↦ norm_sum_le _ _))
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, ‖C a‖ * ‖D b‖ * N ^ (-90 : ℝ) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left
        (productRootCutoffCount_tail_M26 hN hM hMN q₁ q₂ _ _ v₁ v₂ (hc₁ a ha) (hc₂ b hb)) (by positivity)
    _ = _ := by simp only [sum_mul, mul_sum]; rw [sum_comm]

end

end Erdos287.PairPrimeMoment
