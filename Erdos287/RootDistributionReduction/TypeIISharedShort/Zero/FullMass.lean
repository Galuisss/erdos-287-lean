import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.SmallMass
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.LargeMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_sum_five_rotate {α : Type*} [AddCommMonoid α]
    (S A B C D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    (∑ s ∈ S, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f s a b c d) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ s ∈ S, f s a b c d := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm]

def typeIISharedZeroPhysicalLabelMass (F A₁ A₂ R₁ R₂ E J rPhi r Mshort : ℕ)
    (C : Finset ℕ) (M w L R : ℝ) (β : ℕ → ℂ) : ℝ :=
  ∑ s ∈ C, ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂, ∑ r₁ ∈ Icc 1 R₁,
    zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)

theorem typeIISharedZeroPhysicalLabelMass_split (F A₁ A₂ R₁ R₂ E J H rPhi r Mshort : ℕ)
    (C : Finset ℕ) (M w L R : ℝ) (β : ℕ → ℂ) :
    typeIISharedZeroPhysicalLabelMass F A₁ A₂ R₁ R₂ E J rPhi r Mshort C M w L R β =
      typeIISharedSmallZeroLabelMass F A₁ A₂ R₁ R₂ E J H rPhi r Mshort C M w L R β +
        typeIISharedLargeZeroLabelMass F A₁ A₂ R₁ R₂ E J H rPhi r Mshort C M w L R β := by
  unfold typeIISharedZeroPhysicalLabelMass typeIISharedSmallZeroLabelMass typeIISharedLargeZeroLabelMass
  simp only [sum_filter]
  rw [typeIIShared_sum_five_rotate C (Icc 1 A₁) (Icc 1 A₂) (Icc 1 R₂) (Icc 1 R₁)]
  rw [typeIIShared_sum_five_rotate C (Icc 1 A₁) (Icc 1 A₂) (Icc 1 R₂) (Icc 1 R₁)]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro a₁ ha₁
  apply sum_congr rfl
  intro a₂ ha₂
  apply sum_congr rfl
  intro r₂ hr₂
  apply sum_congr rfl
  intro r₁ hr₁
  apply sum_congr rfl
  intro s hs
  have hg : Nat.gcd (F * s * a₁ * r₁) (F * s * a₂ * r₂) =
      Nat.gcd (F * a₁ * r₁) (F * a₂ * r₂) * s := by
    rw [show F * s * a₁ * r₁ = (F * a₁ * r₁) * s by ring,
      show F * s * a₂ * r₂ = (F * a₂ * r₂) * s by ring, Nat.gcd_mul_right]
  rw [hg]
  by_cases h : Nat.gcd (F * a₁ * r₁) (F * a₂ * r₂) * s ≤ H
  · simp only [h, not_lt.mpr h, ite_true, ite_false, add_zero]
  · simp only [h, lt_of_not_ge h, ite_true, ite_false, zero_add]

end
end Erdos287.PairPrimeMoment
