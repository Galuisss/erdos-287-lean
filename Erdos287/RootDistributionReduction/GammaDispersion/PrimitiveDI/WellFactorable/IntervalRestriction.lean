import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntervalClassSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortCompatibleCarrier_restrict (N H : Finset ℕ) (J m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    sharedShortCompatibleCarrier (N.filter p) H J m =
      (sharedShortCompatibleCarrier N H J m).filter (fun nh ↦ p nh.1) := by
  ext nh
  simp only [sharedShortCompatibleCarrier, mem_filter, mem_product]
  tauto

theorem sharedShortCompatibleCarrier_progression (N H : Finset ℕ) (t ℓ m : ℕ) :
    sharedShortCompatibleCarrier (N.filter (fun n : ℕ ↦ n ≡ m [MOD t])) H (t * ℓ) m =
      sharedShortCompatibleCarrier N H (t * ℓ) m := by
  rw [sharedShortCompatibleCarrier_restrict]
  apply filter_eq_self.mpr
  intro nh hnh
  exact ((mem_filter.mp hnh).2).of_dvd (dvd_mul_right t ℓ)

theorem sharedShortIntervalClassRow_eq_restricted (N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c v : ℕ+) (u r : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ) :
    sharedShortIntervalClassRow (N.filter (fun n : ℕ ↦ A ≤ (n : ℤ) ∧ (n : ℤ) < B)) H N H b
      Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale A B =
      sharedShortCompletedClassRow (N.filter (fun n : ℕ ↦ A ≤ (n : ℤ) ∧ (n : ℤ) < B)) H
        (N.filter (fun n : ℕ ↦ A ≤ (n : ℤ) ∧ (n : ℤ) < B)) H b
        Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale := by
  unfold sharedShortIntervalClassRow sharedShortCompletedClassRow
  rw [sharedShortCompatibleCarrier_restrict, sum_filter]

theorem sharedShortGatedIntervalRow_fourier (q : ℕ) [NeZero q]
    (N H : Finset ℕ) (hN : ∀ n ∈ N, n < q) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hb : b.period ∣ Δ * q₁ * q₂) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ)
    (hgap : ∀ n : ℕ, n ∈ N.filter (fun n : ℕ ↦ A ≤ (n : ℤ) ∧ (n : ℤ) < B) →
      (n₁ : ℤ) - n = (s n : ℤ) * t) :
    (∑ nh ∈ sharedShortCompatibleCarrier
      (N.filter (fun n : ℕ ↦ A ≤ (n : ℤ) ∧ (n : ℤ) < B)) H (t * ℓ) n₁,
      sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s nh *
        sharedShortClassCore c v u r β τ z y scale nh) =
      ∑ ξ : ZMod q, typeIISharedIntervalCoefficient q A B ξ *
        sharedShortCompletedClassRow (N.filter (fun n : ℕ ↦ A ≤ (n : ℤ) ∧ (n : ℤ) < B)) H N H b
          Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r
          (sharedShortIntervalTwist q ξ β) τ z y scale := by
  rw [sharedShortGatedRow_eq_completed _ H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hb
    a b₁ b₂ m₀ sign s hgap,
    ← sharedShortIntervalClassRow_eq_restricted N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
      a b₁ b₂ m₀ sign s c v u r β τ z y scale A B]
  exact sharedShortIntervalClassRow_fourier q _ H N H hN b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
    a b₁ b₂ m₀ sign s c v u r β τ z y scale A B

theorem sharedShortIntervalClassRow_eq_progression_restricted (N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c v : ℕ+) (u r : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ) :
    sharedShortIntervalClassRow
      (N.filter (fun n : ℕ ↦ (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ∧ n ≡ n₁ [MOD t])) H N H b
      Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale A B =
      sharedShortCompletedClassRow
        (N.filter (fun n : ℕ ↦ (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ∧ n ≡ n₁ [MOD t])) H
        (N.filter (fun n : ℕ ↦ (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ∧ n ≡ n₁ [MOD t])) H b
        Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale := by
  unfold sharedShortIntervalClassRow sharedShortCompletedClassRow
  rw [sharedShortCompatibleCarrier_restrict, sum_filter]
  apply sum_congr rfl
  intro nh hnh
  have hn : nh.1 ≡ n₁ [MOD t] := ((mem_filter.mp hnh).2).of_dvd (dvd_mul_right t ℓ)
  simp only [hn, and_true]

theorem sharedShortGatedProgressionIntervalRow_fourier (q : ℕ) [NeZero q]
    (N H : Finset ℕ) (hN : ∀ n ∈ N, n < q) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hb : b.period ∣ Δ * q₁ * q₂) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ)
    (hgap : ∀ n : ℕ, n ∈ N.filter (fun n : ℕ ↦ (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ∧ n ≡ n₁ [MOD t]) →
      (n₁ : ℤ) - n = (s n : ℤ) * t) :
    (∑ nh ∈ sharedShortCompatibleCarrier
      (N.filter (fun n : ℕ ↦ (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ∧ n ≡ n₁ [MOD t])) H (t * ℓ) n₁,
      sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s nh *
        sharedShortClassCore c v u r β τ z y scale nh) =
      ∑ ξ : ZMod q, typeIISharedIntervalCoefficient q A B ξ *
        sharedShortCompletedClassRow
          (N.filter (fun n : ℕ ↦ (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ∧ n ≡ n₁ [MOD t])) H N H b
          Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r
          (sharedShortIntervalTwist q ξ β) τ z y scale := by
  rw [sharedShortGatedRow_eq_completed _ H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hb
    a b₁ b₂ m₀ sign s hgap,
    ← sharedShortIntervalClassRow_eq_progression_restricted N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
      a b₁ b₂ m₀ sign s c v u r β τ z y scale A B]
  exact sharedShortIntervalClassRow_fourier q _ H N H hN b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
    a b₁ b₂ m₀ sign s c v u r β τ z y scale A B

end
end Erdos287.PairPrimeMoment
