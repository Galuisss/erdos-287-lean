import Erdos287.Kloosterman.Completion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem finite_matrix_frequency_exchange {α β : Type*} [Fintype α] [Fintype β]
    (I J : Finset ℕ) (F : ℕ → ℕ → α → β → ℂ) :
    (∑ m ∈ I, ∑ n ∈ J, ∑ a : α, ∑ b : β, F m n a b) =
      ∑ a : α, ∑ b : β, ∑ m ∈ I, ∑ n ∈ J, F m n a b := by
  conv_lhs =>
    arg 2; ext m
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]

theorem reciprocal_matrix_completion (U V : ℕ) [NeZero U] [NeZero V]
    (I J : Finset ℕ) (W : ℕ → ℕ → ℂ) (d₁ d₂ : ℤ) :
    (∑ m ∈ I, ∑ n ∈ J, W m n *
      Kloosterman.reciprocalPhase U d₁ (m : ZMod U) *
      Kloosterman.reciprocalPhase V d₂ (n : ZMod V)) =
    (((U * V : ℕ) : ℂ))⁻¹ *
      ∑ a : ZMod U, ∑ b : ZMod V,
        Kloosterman.completeKloosterman U (-a) d₁ * Kloosterman.completeKloosterman V (-b) d₂ *
          ∑ m ∈ I, ∑ n ∈ J, W m n *
            ZMod.stdAddChar (a * (m : ZMod U)) * ZMod.stdAddChar (b * (n : ZMod V)) := by
  simp_rw [Kloosterman.reciprocalPhase_fourier]
  rw [Nat.cast_mul, mul_inv_rev]
  simp only [mul_sum, sum_mul]
  rw [finite_matrix_frequency_exchange]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

end

end Erdos287.PairPrimeMoment
