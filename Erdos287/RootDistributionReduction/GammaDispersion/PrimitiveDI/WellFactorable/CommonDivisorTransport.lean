import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationChar

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local instance] lcmNeZero

theorem dilatedCRTAddChar_eq_common_expression
    (A Q₁ Q₂ c₁ c₂ m₀ n₀ Δ q₁ q₂ r₁ r₂ s m n d dL dR : ℕ)
    [NeZero A] [NeZero Q₁] [NeZero Q₂] [NeZero Δ] [NeZero q₁] [NeZero q₂]
    [NeZero r₁] [NeZero r₂] [NeZero s] [NeZero m] [NeZero d] [NeZero dL] [NeZero dR]
    (hc : longInverseResidue Q₁ c₁ m₀ ≡ longInverseResidue Q₂ c₂ n₀ [MOD Nat.gcd Q₁ Q₂])
    (C a b₁ b₂ base t : ℤ)
    (hC : C = ((A * mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m₀)
      (longInverseResidue Q₂ c₂ n₀) hc : ℕ) : ℤ))
    (hd : d = dL * dR) (hperiod : A * Nat.lcm Q₁ Q₂ = Δ * q₁ * q₂ * (r₁ * r₂ * s))
    (S : SharedWFFullRootSpec Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n
      ((d : ℤ) * C) a (sharedAuxZeroLift q₁ dR b₁) (sharedAuxZeroLift q₂ dL b₂) ((d : ℤ) * base) t)
    (h : ℤ) :
    dilatedCRTAddChar A Q₁ Q₂ c₁ c₂ m₀ n₀ hc h =
      sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n
        a (sharedAuxZeroLift q₁ dR b₁) (sharedAuxZeroLift q₂ dL b₂) ((d : ℤ) * base) t h := by
  have he := sharedCommonExpanded_phase Δ q₁ q₂ r₁ r₂ s m n d dL dR (A * Nat.lcm Q₁ Q₂)
    hd hperiod C a b₁ b₂ base t S h
  unfold dilatedCRTAddChar
  simpa only [hC, Int.cast_mul, Int.cast_natCast] using he

end

end Erdos287.PairPrimeMoment
