import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CompletedClassSource
import Erdos287.RootDistributionReduction.TypeIISharedShort.Interval.Fourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortIntervalTwist (q : ℕ) [NeZero q] (ξ : ZMod q) (β : ℕ → ℂ) (n : ℕ) : ℂ :=
  β n * ZMod.stdAddChar (ξ * (n : ZMod q))

theorem sharedShortIntervalTwist_norm (q : ℕ) [NeZero q] (ξ : ZMod q)
    (β : ℕ → ℂ) (n : ℕ) : ‖sharedShortIntervalTwist q ξ β n‖ = ‖β n‖ :=
  twisted_short_column_norm β ξ n

theorem sharedShortClassCore_twist (q : ℕ) [NeZero q] (ξ : ZMod q)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (p : ℕ × ℕ) :
    sharedShortClassCore c v u r (sharedShortIntervalTwist q ξ β) τ z y scale p =
      ZMod.stdAddChar (ξ * (p.1 : ZMod q)) * sharedShortClassCore c v u r β τ z y scale p := by
  unfold sharedShortClassCore sharedShortFourierColumn sharedShortIntervalTwist
  ring

def sharedShortIntervalClassRow (Ng Hg N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c v : ℕ+) (u r : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ) : ℂ :=
  ∑ p ∈ sharedShortCompatibleCarrier N H (t * ℓ) n₁,
    if A ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) < B then
      sharedShortGatedClassWeight Ng Hg b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s
        (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) p) *
        sharedShortClassCore c v u r β τ z y scale p
    else 0

theorem sharedShortIntervalClassRow_fourier (q : ℕ) [NeZero q]
    (Ng Hg N H : Finset ℕ) (hN : ∀ n ∈ N, n < q) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c v : ℕ+) (u r : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ) :
    sharedShortIntervalClassRow Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
      a b₁ b₂ m₀ sign s c v u r β τ z y scale A B =
      ∑ ξ : ZMod q, typeIISharedIntervalCoefficient q A B ξ *
        sharedShortCompletedClassRow Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
          a b₁ b₂ m₀ sign s c v u r (sharedShortIntervalTwist q ξ β) τ z y scale := by
  unfold sharedShortIntervalClassRow sharedShortCompletedClassRow
  simp_rw [sharedShortClassCore_twist]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hn := (mem_product.mp (mem_filter.mp hp).1).1
  have he := typeIIShared_interval_fourier (q := q) A B (hN p.1 hn)
  calc
    _ = (if A ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) < B then (1 : ℂ) else 0) *
        (sharedShortGatedClassWeight Ng Hg b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s
          (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) p) *
          sharedShortClassCore c v u r β τ z y scale p) := by
      split_ifs <;> simp only [one_mul, zero_mul]
    _ = _ := by rw [he]; simp only [sum_mul]; apply sum_congr rfl; intro ξ hξ; ring

theorem sharedShortIntervalClassRow_cauchy (q : ℕ) [NeZero q]
    (Ng Hg N H : Finset ℕ) (hN : ∀ n ∈ N, n < q) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hℓ : 0 < ℓ) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale A B : ℤ) :
    ‖sharedShortIntervalClassRow Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
      a b₁ b₂ m₀ sign s c v u r β τ z y scale A B‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ) *
        (((Δ * q₁ * q₂ : ℕ) : ℝ) ^ 2 *
          (sharedShortSquaredKernelSource c v u r N H (t * ℓ * (Δ * q₁ * q₂))
            (Δ * q₁ * q₂) (sharedShortIntervalTwist q ξ β) τ z y scale).re) := by
  rw [sharedShortIntervalClassRow_fourier q Ng Hg N H hN b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
    a b₁ b₂ m₀ sign s c v u r β τ z y scale A B]
  have hlog : 0 ≤ 3 + 2 * Real.log q := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have := Real.log_nonneg hq
    positivity
  apply (weighted_complex_sum_sq_le univ _ _ (fun ξ : ZMod q ↦ intervalFrequencyEnvelope q (-ξ))
    (fun ξ hξ ↦ typeIISharedIntervalCoefficient_le A B ξ)).trans
  apply (mul_le_mul_of_nonneg_right neg_intervalFrequencyEnvelope_l1
    (sum_nonneg fun ξ hξ ↦ mul_nonneg (intervalFrequencyEnvelope_nonneg _) (sq_nonneg _))).trans
  apply mul_le_mul_of_nonneg_left _ hlog
  apply sum_le_sum
  intro ξ hξ
  exact mul_le_mul_of_nonneg_left
    (sharedShortCompletedClassRow_cauchy Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hℓ
      a b₁ b₂ m₀ sign s c v u r (sharedShortIntervalTwist q ξ β) τ z y scale)
    (intervalFrequencyEnvelope_nonneg _)

end

end Erdos287.PairPrimeMoment
