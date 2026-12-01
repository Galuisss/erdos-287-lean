import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedClassWeight
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassSquare

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortClassCore (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (p : ℕ × ℕ) : ℂ :=
  sharedShortFourierColumn β τ z y p.1 p.2 *
    Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * (p.2 : ℤ))
      (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (p.1 : ZMod (DIPoisson.cellModulus v c)))

def sharedShortCompletedClassRow (Ng Hg N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c v : ℕ+) (u r : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) : ℂ :=
  ∑ p ∈ sharedShortCompatibleCarrier N H (t * ℓ) n₁,
    sharedShortGatedClassWeight Ng Hg b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s
      (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) p) *
      sharedShortClassCore c v u r β τ z y scale p

theorem sharedShortGatedRow_eq_completed (N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hb : b.period ∣ Δ * q₁ * q₂) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (hgap : ∀ n ∈ N, (n₁ : ℤ) - n = (s n : ℤ) * t)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    (∑ p ∈ sharedShortCompatibleCarrier N H (t * ℓ) n₁,
      sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s p *
        sharedShortClassCore c v u r β τ z y scale p) =
    sharedShortCompletedClassRow N H N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale := by
  unfold sharedShortCompletedClassRow
  apply sum_congr rfl
  intro p hp
  rw [sharedShortGatedClassWeight_eq N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hb
    a b₁ b₂ m₀ sign s hgap p (mem_filter.mp hp).1]

theorem sharedShortCompletedClassRow_cauchy (Ng Hg N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hℓ : 0 < ℓ) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    ‖sharedShortCompletedClassRow Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale‖ ^ 2 ≤
    (((Δ * q₁ * q₂ : ℕ) : ℝ) ^ 2) *
      (sharedShortSquaredKernelSource c v u r N H (t * ℓ * (Δ * q₁ * q₂)) (Δ * q₁ * q₂) β τ z y scale).re := by
  have hD : 0 < Δ * q₁ * q₂ := Nat.mul_pos (Nat.mul_pos (NeZero.pos Δ) (NeZero.pos q₁)) (NeZero.pos q₂)
  have he := sharedShortSquaredKernelSource_eq_class_squares c v u r N H (t * ℓ) (Δ * q₁ * q₂)
    (Nat.mul_pos ht hℓ) hD β τ z y scale
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re] at hr
  rw [hr]
  exact sharedShort_class_cauchy_extend N H (t * ℓ) (Δ * q₁ * q₂) n₁ (Nat.mul_pos ht hℓ) hD
    (sharedShortClassCore c v u r β τ z y scale)
    (sharedShortGatedClassWeight Ng Hg b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s)
    (fun k hk ↦ sharedShortGatedClassWeight_norm_le Ng Hg b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s k)

def sharedShortNativeProductLevels (N : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (typeIISharedPairs N D).image (fun p ↦ p.1 * p.2)

def sharedShortNativeFrequencies (N H : Finset ℕ) (D J : ℕ) (scale : ℤ) : Finset ℤ :=
  (typeIISharedPairs N D ×ˢ typeIISharedPairs H J).image
    (fun p ↦ scale * typeIISharedDeterminant p.1.1 p.1.2 p.2)

theorem sharedShortCompletedClassRow_native_columns (Ng Hg N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hℓ : 0 < ℓ) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (c v : ℕ+) (u r : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    ‖sharedShortCompletedClassRow Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c v u r β τ z y scale‖ ^ 2 ≤
    (((Δ * q₁ * q₂ : ℕ) : ℝ) ^ 2) *
      (∑ k ∈ sharedShortNativeProductLevels N (t * ℓ * (Δ * q₁ * q₂)),
        ∑ w ∈ sharedShortNativeFrequencies N H (t * ℓ * (Δ * q₁ * q₂)) (Δ * q₁ * q₂) scale,
          sharedShortProductColumn N H (t * ℓ * (Δ * q₁ * q₂)) (Δ * q₁ * q₂) β τ z y scale k w *
            typeISecondNativeKernel c v (u * k) w r).re := by
  have he := sharedShortSquaredKernelSource_eq_productColumns c v u r N H
    (t * ℓ * (Δ * q₁ * q₂)) (Δ * q₁ * q₂) β τ z y scale
    (sharedShortNativeProductLevels N (t * ℓ * (Δ * q₁ * q₂)))
    (sharedShortNativeFrequencies N H (t * ℓ * (Δ * q₁ * q₂)) (Δ * q₁ * q₂) scale)
    (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩)
    (fun p hp h hh ↦ mem_image.mpr ⟨(p, h), mem_product.mpr ⟨hp, hh⟩, rfl⟩)
  rw [← he]
  exact sharedShortCompletedClassRow_cauchy Ng Hg N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hℓ
    a b₁ b₂ m₀ sign s c v u r β τ z y scale

end

end Erdos287.PairPrimeMoment
