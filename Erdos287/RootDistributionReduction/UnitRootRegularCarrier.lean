import Erdos287.RootDistributionReduction.UnitRegularMellin
import Erdos287.RootDistributionReduction.UnitRootSectors

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem finite_two_label_exchange {α β γ : Type*} (S : Finset α) (T : Finset β) (Q : Finset γ)
    (F : α → β → γ → ℂ) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ q ∈ Q, F a b q) = ∑ q ∈ Q, ∑ a ∈ S, ∑ b ∈ T, F a b q := by
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]

def unitRootRegularCoefficient {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (V : Finset ℕ) (β₀ : ℕ → ℂ) (p : ℤ × ℤ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) * unitRegularCoefficient q₁ q₂ (c₁ a) (c₂ b) V β₀ p

/-- All original signed root weights are in the second column. The first
frequency variable remains independent before and after Mellin separation. -/
theorem unitRootRegularSum_eq_carrier {α β : Type*} (negative : Bool)
    (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ) (N M : ℝ)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) :
    unitRootRegularSum negative S T C D N M q₁ q₂ c₁ c₂ V β₀ =
      ∑ p ∈ unitRegularCarrier negative N M q₁ q₂,
        unitRootRegularCoefficient S T C D q₁ q₂ c₁ c₂ V β₀ p *
          (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
            𝓕 (DICutoff.schwartzPhi DICutoff.order) (M * (p.1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
              Kloosterman.sum (Nat.lcm q₁ q₂) (p.1 : ZMod (Nat.lcm q₁ q₂)) (p.2 : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  unfold unitRootRegularSum
  simp_rw [unitPositiveBSum_eq_carrier]
  simp only [mul_sum]
  rw [finite_two_label_exchange]
  apply sum_congr rfl
  intro p hp
  simp only [unitRootRegularCoefficient, sum_mul]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  ring

theorem unitRootRegularBlock_eq_native {α β : Type*} (negative : Bool)
    (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ) (N M : ℝ)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) (ν : ℕ × ℕ × ℕ) :
    (∑ p ∈ unitRegularBlock negative N M q₁ q₂ ν,
      unitRootRegularCoefficient S T C D q₁ q₂ c₁ c₂ V β₀ p * (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
        𝓕 (DICutoff.schwartzPhi DICutoff.order) (M * (p.1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
          Kloosterman.sum (Nat.lcm q₁ q₂) (p.1 : ZMod (Nat.lcm q₁ q₂)) (p.2 : ZMod (Nat.lcm q₁ q₂))) =
      poissonBlockKloostermanSum (unitRegularBlock negative N M q₁ q₂ ν)
        (unitRootRegularCoefficient S T C D q₁ q₂ c₁ c₂ V β₀) DICutoff.order M (unitRegularSign negative)
        (fun p ↦ p.1.natAbs) (fun p ↦ p.2.toNat) (fun _ ↦ Nat.lcm q₁ q₂) := by
  classical
  unfold poissonBlockKloostermanSum
  apply sum_congr rfl
  intro p hp
  have hcarrier := (mem_filter.mp hp).1
  have hs := unitRegularCarrier_sign hcarrier
  have hb := (unitRegularCarrier_b_bounds hcarrier).1.le
  have hz : ((p.2.toNat : ℕ) : ZMod (Nat.lcm q₁ q₂)) = (p.2 : ZMod (Nat.lcm q₁ q₂)) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ZMod (Nat.lcm q₁ q₂)))
      (Int.toNat_of_nonneg hb)
  have hhs : (unitRegularSign negative : ZMod (Nat.lcm q₁ q₂)) *
      (p.1.natAbs : ZMod (Nat.lcm q₁ q₂)) = (p.1 : ZMod (Nat.lcm q₁ q₂)) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : ZMod (Nat.lcm q₁ q₂))) hs
  rw [hs, hz, hhs]
  dsimp only
  push_cast
  rfl

theorem unitRootRegularSum_dyadic_native {α β : Type*} (negative : Bool)
    (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ) (N M : ℝ)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) :
    unitRootRegularSum negative S T C D N M q₁ q₂ c₁ c₂ V β₀ =
      ∑ ν ∈ (unitRegularCarrier negative N M q₁ q₂).image
          (fun p ↦ geometricFrequencyBoxIndex p.1 p.2 (Nat.lcm q₁ q₂)),
        poissonBlockKloostermanSum (unitRegularBlock negative N M q₁ q₂ ν)
          (unitRootRegularCoefficient S T C D q₁ q₂ c₁ c₂ V β₀) DICutoff.order M (unitRegularSign negative)
          (fun p ↦ p.1.natAbs) (fun p ↦ p.2.toNat) (fun _ ↦ Nat.lcm q₁ q₂) := by
  classical
  rw [unitRootRegularSum_eq_carrier]
  rw [sum_geometricFrequencyBoxes (unitRegularCarrier negative N M q₁ q₂)
    (fun p ↦ p.1) (fun p ↦ p.2) (fun _ ↦ Nat.lcm q₁ q₂)]
  apply sum_congr rfl
  intro ν hν
  exact unitRootRegularBlock_eq_native negative S T C D N M q₁ q₂ c₁ c₂ V β₀ ν

end

end Erdos287.PairPrimeMoment
