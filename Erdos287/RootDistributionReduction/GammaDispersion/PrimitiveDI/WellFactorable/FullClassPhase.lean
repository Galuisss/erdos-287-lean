import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CompletedClassSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullData

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

def sharedWFNativeC (r₂ n₁ : ℕ) [NeZero r₂] [NeZero n₁] : ℕ+ :=
  ⟨r₂ * n₁, Nat.mul_pos (NeZero.pos r₂) (NeZero.pos n₁)⟩

def sharedWFNativeV (q₂ : ℕ) [NeZero q₂] : ℕ+ := ⟨q₂, NeZero.pos q₂⟩

theorem sharedWFNatReciprocal_congr (q q' x x' : ℕ) [NeZero q] [NeZero q']
    (hq : q = q') (hx : x = x') (d d' : ℤ) (hd : d = d') :
    Kloosterman.reciprocalPhase q d (x : ZMod q) =
      Kloosterman.reciprocalPhase q' d' (x' : ZMod q') := by
  subst q'
  subst x'
  subst d'
  rfl

theorem sharedWF_reciprocal_eq_cell (Δ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ)
    [NeZero q₂] [NeZero r₂] [NeZero n₁] (a t sign : ℤ) (h : ℕ) :
    Kloosterman.reciprocalPhase ((q₂ * r₂) * n₁) ((sign * (h : ℤ)) * a * t)
      (((Δ * (q₁ * r₁) * n₂ : ℕ) : ZMod ((q₂ * r₂) * n₁))) =
    Kloosterman.reciprocalPhase (DIPoisson.cellModulus (sharedWFNativeV q₂) (sharedWFNativeC r₂ n₁))
      ((sign * a * t) * (h : ℤ))
      (((((Δ * q₁) * r₁ : ℕ) : ZMod (DIPoisson.cellModulus (sharedWFNativeV q₂) (sharedWFNativeC r₂ n₁)))) *
        (n₂ : ZMod (DIPoisson.cellModulus (sharedWFNativeV q₂) (sharedWFNativeC r₂ n₁)))) := by
  have hmod : (q₂ * r₂) * n₁ =
      DIPoisson.cellModulus (sharedWFNativeV q₂) (sharedWFNativeC r₂ n₁) := by
    change (q₂ * r₂) * n₁ = q₂ * (r₂ * n₁)
    ring
  have he := sharedWFNatReciprocal_congr ((q₂ * r₂) * n₁)
    (DIPoisson.cellModulus (sharedWFNativeV q₂) (sharedWFNativeC r₂ n₁))
    (Δ * (q₁ * r₁) * n₂) (((Δ * q₁) * r₁) * n₂) hmod (by ring)
    ((sign * (h : ℤ)) * a * t) ((sign * a * t) * (h : ℤ)) (by ring)
  simpa only [Nat.cast_mul] using he

theorem sharedWF_full_expression_class_factor (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero n₁]
    (a b₁ b₂ m₀ t sign : ℤ) (s : ℕ → ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (p : ℕ × ℕ) :
    (if b.gate n₁ p.1 ∧ (s p.1).Coprime (Δ * q₁ * q₂) then
      sharedWFFullExpression Δ q₁ q₂ r₁ r₂ (s p.1) n₁ p.1
        a b₁ b₂ m₀ t (sign * (p.2 : ℤ)) else 0) *
      sharedShortFourierColumn β τ z y p.1 p.2 =
    Complex.exp (2 * Real.pi * Complex.I * (((sign * (p.2 : ℤ)) * a : ℤ) : ℂ) /
      (((Δ * (q₁ * r₁) * (q₂ * r₂) * s p.1 * n₁ : ℕ) : ℂ))) *
      sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s p *
      sharedShortClassCore (sharedWFNativeC r₂ n₁) (sharedWFNativeV q₂) (Δ * q₁) r₁
        β τ z y (sign * a * t) p := by
  by_cases hg : b.gate n₁ p.1 ∧ (s p.1).Coprime (Δ * q₁ * q₂)
  · simp only [ite_eq_left hg, sharedWFFullExpression, sharedShortGatedClassPhase, sharedShortClassCore]
    rw [sharedWF_reciprocal_eq_cell]
    ring
  · simp only [ite_eq_right hg, zero_mul, sharedShortGatedClassPhase, mul_zero]

end

end Erdos287.PairPrimeMoment
