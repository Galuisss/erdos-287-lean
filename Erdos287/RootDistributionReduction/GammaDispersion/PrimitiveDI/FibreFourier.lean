import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.FiniteFourier
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.BasePhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem finite_matrix_fibres {α β : Type*} [Fintype α] [Fintype β]
    (I J : Finset ℕ) (f : ℕ → α) (g : ℕ → β) (W : ℕ → ℕ → ℂ) (P : α → β → ℂ) :
    (∑ m ∈ I, ∑ n ∈ J, W m n * P (f m) (g n)) =
      ∑ a : α, ∑ b : β, P a b *
        ∑ m ∈ I.filter (fun m : ℕ ↦ f m = a), ∑ n ∈ J.filter (fun n : ℕ ↦ g n = b), W m n := by
  calc
    _ = ∑ a : α, ∑ m ∈ I.filter (fun m : ℕ ↦ f m = a), ∑ n ∈ J, W m n * P (f m) (g n) :=
      (sum_fiberwise I f (fun m : ℕ ↦ ∑ n ∈ J, W m n * P (f m) (g n))).symm
    _ = ∑ a : α, ∑ b : β, ∑ m ∈ I.filter (fun m : ℕ ↦ f m = a),
        ∑ n ∈ J.filter (fun n : ℕ ↦ g n = b), W m n * P (f m) (g n) := by
      apply sum_congr rfl
      intro a ha
      conv_lhs =>
        arg 2; ext m
        rw [← sum_fiberwise J g (fun n : ℕ ↦ W m n * P (f m) (g n))]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hm).2, (mem_filter.mp hn).2, mul_comm]

theorem reciprocal_matrix_completion_base_fibres (B U V : ℕ) [NeZero B] [NeZero U] [NeZero V]
    (I J : Finset ℕ) (W : ℕ → ℕ → ℂ) (P : ZMod B → ZMod B → ℂ) (d₁ d₂ : ℤ) :
    (∑ m ∈ I, ∑ n ∈ J, W m n * P (m : ZMod B) (n : ZMod B) *
      Kloosterman.reciprocalPhase U d₁ (m : ZMod U) *
      Kloosterman.reciprocalPhase V d₂ (n : ZMod V)) =
    ∑ a : ZMod B, ∑ b : ZMod B, P a b *
      ((((U * V : ℕ) : ℂ))⁻¹ *
        ∑ k : ZMod U, ∑ l : ZMod V,
          Kloosterman.completeKloosterman U (-k) d₁ * Kloosterman.completeKloosterman V (-l) d₂ *
            ∑ m ∈ I.filter (fun m : ℕ ↦ (m : ZMod B) = a),
              ∑ n ∈ J.filter (fun n : ℕ ↦ (n : ZMod B) = b),
              W m n * ZMod.stdAddChar (k * (m : ZMod U)) * ZMod.stdAddChar (l * (n : ZMod V))) := by
  have hs := finite_matrix_fibres I J (fun m : ℕ ↦ (m : ZMod B)) (fun n : ℕ ↦ (n : ZMod B))
    (fun m n : ℕ ↦ W m n * Kloosterman.reciprocalPhase U d₁ (m : ZMod U) *
      Kloosterman.reciprocalPhase V d₂ (n : ZMod V)) P
  have he : (∑ m ∈ I, ∑ n ∈ J, W m n * P (m : ZMod B) (n : ZMod B) *
      Kloosterman.reciprocalPhase U d₁ (m : ZMod U) *
      Kloosterman.reciprocalPhase V d₂ (n : ZMod V)) =
      ∑ a : ZMod B, ∑ b : ZMod B, P a b *
        ∑ m ∈ I.filter (fun m : ℕ ↦ (m : ZMod B) = a),
          ∑ n ∈ J.filter (fun n : ℕ ↦ (n : ZMod B) = b),
          W m n * Kloosterman.reciprocalPhase U d₁ (m : ZMod U) *
            Kloosterman.reciprocalPhase V d₂ (n : ZMod V) := by
    rw [← hs]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [reciprocal_matrix_completion U V]

theorem PrimitiveBaseGates.phase_eq_zmod_classes (b : PrimitiveBaseGates) (m n : ℕ) (h : ℤ) :
    b.phase m n h = b.phase (m : ZMod b.period).val (n : ZMod b.period).val h := by
  simpa only [ZMod.val_natCast] using b.phase_eq_residues m n h

end

end Erdos287.PairPrimeMoment
