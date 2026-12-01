import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullReciprocal
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationChar

namespace Erdos287.PairPrimeMoment

noncomputable section

structure SharedWFFullRootSpec (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ) (C a b₁ b₂ m₀ t : ℤ) : Prop where
  fixed_coprime : Δ.Coprime (q₁ * (q₂ * (r₁ * r₂ * s)))
  left_coprime : q₁.Coprime (q₂ * (r₁ * r₂ * s))
  right_coprime : q₂.Coprime (r₁ * r₂ * s)
  long_coprime : r₁.Coprime r₂
  difference : (n₁ : ℤ) - n₂ = (s : ℤ) * t
  inverse_coprime : (Δ * (q₁ * r₁) * n₂).Coprime ((q₂ * r₂) * n₁)
  main_left : (C : ZMod (r₁ * s)) * (n₁ : ZMod (r₁ * s)) = (a : ZMod (r₁ * s))
  main_right : (C : ZMod (r₂ * s)) * (n₂ : ZMod (r₂ * s)) = (a : ZMod (r₂ * s))
  aux_left : (C : ZMod q₁) * (n₁ : ZMod q₁) = (b₁ : ZMod q₁)
  aux_right : (C : ZMod q₂) * (n₂ : ZMod q₂) = (b₂ : ZMod q₂)
  base_class : (C : ZMod Δ) = (m₀ : ZMod Δ)
  unit_main_left : IsUnit (n₁ : ZMod (r₁ * s))
  unit_main_right : IsUnit (n₂ : ZMod (r₂ * s))
  unit_aux_left : IsUnit (((Δ * q₂ * (r₁ * r₂ * s) * n₁ : ℕ) : ZMod q₁))
  unit_aux_right : IsUnit (((Δ * q₁ * (r₁ * r₂ * s) * n₂ : ℕ) : ZMod q₂))
  unit_base_modulus : IsUnit (((q₁ * q₂ * (r₁ * r₂ * s) : ℕ) : ZMod Δ))
  unit_base_left : IsUnit (n₁ : ZMod Δ)

def sharedWFFullExpression (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero n₁]
    (a b₁ b₂ m₀ t h : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((h * a : ℤ) : ℂ) /
    (((Δ * (q₁ * r₁) * (q₂ * r₂) * s * n₁ : ℕ) : ℂ))) *
      Kloosterman.reciprocalPhase ((q₂ * r₂) * n₁) (h * a * t)
        (((Δ * (q₁ * r₁) * n₂ : ℕ) : ZMod ((q₂ * r₂) * n₁))) *
      sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h s n₂

theorem SharedWFFullRootSpec.phase_eq {Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ}
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₁] [NeZero r₂] [NeZero s] [NeZero n₁]
    {C a b₁ b₂ m₀ t : ℤ} (S : SharedWFFullRootSpec Δ q₁ q₂ r₁ r₂ s n₁ n₂ C a b₁ b₂ m₀ t) (h : ℤ) :
    ZMod.stdAddChar (((h * C : ℤ) : ZMod (Δ * q₁ * q₂ * (r₁ * r₂ * s)))) =
      sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s n₁ n₂ a b₁ b₂ m₀ t h :=
  sharedWFFull_reciprocal_phase Δ q₁ q₂ r₁ r₂ s n₁ n₂ S.fixed_coprime S.left_coprime S.right_coprime
    S.long_coprime C a b₁ b₂ m₀ t h S.difference S.inverse_coprime S.main_left S.main_right
    S.aux_left S.aux_right S.base_class S.unit_main_left S.unit_main_right S.unit_aux_left
    S.unit_aux_right S.unit_base_modulus S.unit_base_left

attribute [local instance] lcmNeZero

theorem dilatedCRTAddChar_eq_full_expression (A Q₁ Q₂ c₁ c₂ n₁ n₂ Δ q₁ q₂ r₁ r₂ s : ℕ)
    [NeZero A] [NeZero Q₁] [NeZero Q₂] [NeZero Δ] [NeZero q₁] [NeZero q₂]
    [NeZero r₁] [NeZero r₂] [NeZero s] [NeZero n₁]
    (hc : longInverseResidue Q₁ c₁ n₁ ≡ longInverseResidue Q₂ c₂ n₂ [MOD Nat.gcd Q₁ Q₂])
    (C a b₁ b₂ m₀ t : ℤ)
    (hC : C = ((A * mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ n₁)
      (longInverseResidue Q₂ c₂ n₂) hc : ℕ) : ℤ))
    (hperiod : A * Nat.lcm Q₁ Q₂ = Δ * q₁ * q₂ * (r₁ * r₂ * s))
    (S : SharedWFFullRootSpec Δ q₁ q₂ r₁ r₂ s n₁ n₂ C a b₁ b₂ m₀ t) (h : ℤ) :
    dilatedCRTAddChar A Q₁ Q₂ c₁ c₂ n₁ n₂ hc h =
      sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s n₁ n₂ a b₁ b₂ m₀ t h := by
  unfold dilatedCRTAddChar
  have he : (h : ZMod (A * Nat.lcm Q₁ Q₂)) *
      ((A * mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ n₁)
        (longInverseResidue Q₂ c₂ n₂) hc : ℕ) : ZMod (A * Nat.lcm Q₁ Q₂)) =
      (((h * C : ℤ) : ZMod (A * Nat.lcm Q₁ Q₂))) := by
    rw [hC]
    push_cast
    ring
  rw [he, integerChar_modulus_eq _ _ hperiod]
  exact S.phase_eq h

end

end Erdos287.PairPrimeMoment
