import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntegerRootClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalCharacter

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sharedWFFull_reciprocal_phase (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₁] [NeZero r₂] [NeZero s] [NeZero n₁]
    (hΔ : Δ.Coprime (q₁ * (q₂ * (r₁ * r₂ * s))))
    (hq₁ : q₁.Coprime (q₂ * (r₁ * r₂ * s))) (hq₂ : q₂.Coprime (r₁ * r₂ * s))
    (hrr : r₁.Coprime r₂) (C a b₁ b₂ m₀ t h : ℤ)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hcop : (Δ * (q₁ * r₁) * n₂).Coprime ((q₂ * r₂) * n₁))
    (hCmain₁ : (C : ZMod (r₁ * s)) * (n₁ : ZMod (r₁ * s)) = (a : ZMod (r₁ * s)))
    (hCmain₂ : (C : ZMod (r₂ * s)) * (n₂ : ZMod (r₂ * s)) = (a : ZMod (r₂ * s)))
    (hCaux₁ : (C : ZMod q₁) * (n₁ : ZMod q₁) = (b₁ : ZMod q₁))
    (hCaux₂ : (C : ZMod q₂) * (n₂ : ZMod q₂) = (b₂ : ZMod q₂))
    (hCbase : (C : ZMod Δ) = (m₀ : ZMod Δ))
    (hnmain₁ : IsUnit (n₁ : ZMod (r₁ * s))) (hnmain₂ : IsUnit (n₂ : ZMod (r₂ * s)))
    (hu₁ : IsUnit (((Δ * q₂ * (r₁ * r₂ * s) * n₁ : ℕ) : ZMod q₁)))
    (hu₂ : IsUnit (((Δ * q₁ * (r₁ * r₂ * s) * n₂ : ℕ) : ZMod q₂)))
    (hu₀ : IsUnit (((q₁ * q₂ * (r₁ * r₂ * s) : ℕ) : ZMod Δ)))
    (hnbase : IsUnit (n₁ : ZMod Δ)) :
    ZMod.stdAddChar (((h * C : ℤ) : ZMod (Δ * q₁ * q₂ * (r₁ * r₂ * s)))) =
      Complex.exp (2 * Real.pi * Complex.I * ((h * a : ℤ) : ℂ) /
        (((Δ * (q₁ * r₁) * (q₂ * r₂) * s * n₁ : ℕ) : ℂ))) *
        Kloosterman.reciprocalPhase ((q₂ * r₂) * n₁) (h * a * t)
          (((Δ * (q₁ * r₁) * n₂ : ℕ) : ZMod ((q₂ * r₂) * n₁))) *
        sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h s n₂ := by
  let c := sharedWFReferenceRoot a t Δ q₁ q₂ r₁ r₂ s n₁ n₂
  have hleft := sharedWFReferenceRoot_left a t Δ q₁ q₂ r₁ r₂ s n₁ n₂ ht hcop
  have hright := sharedWFReferenceRoot_right a t Δ q₁ q₂ r₁ r₂ s n₁ n₂ (NeZero.pos n₁) ht hcop
  have hcaux₁ : (c : ZMod q₁) * (n₁ : ZMod q₁) = (a : ZMod q₁) :=
    integer_root_mul_class (Δ * (q₁ * r₁) * s) q₁ ⟨Δ * r₁ * s, by ring⟩ c a n₁ hleft
  have hcaux₂ : (c : ZMod q₂) * (n₂ : ZMod q₂) = (a : ZMod q₂) :=
    integer_root_mul_class ((q₂ * r₂) * s) q₂ ⟨r₂ * s, by ring⟩ c a n₂ hright
  have hcbase : (c : ZMod Δ) * (n₁ : ZMod Δ) = (a : ZMod Δ) :=
    integer_root_mul_class (Δ * (q₁ * r₁) * s) Δ ⟨q₁ * r₁ * s, by ring⟩ c a n₁ hleft
  have hcmain₁ : (c : ZMod (r₁ * s)) * (n₁ : ZMod (r₁ * s)) = (a : ZMod (r₁ * s)) :=
    integer_root_mul_class (Δ * (q₁ * r₁) * s) (r₁ * s) ⟨Δ * q₁, by ring⟩ c a n₁ hleft
  have hcmain₂ : (c : ZMod (r₂ * s)) * (n₂ : ZMod (r₂ * s)) = (a : ZMod (r₂ * s)) :=
    integer_root_mul_class ((q₂ * r₂) * s) (r₂ * s) ⟨q₂, by ring⟩ c a n₂ hright
  have hR := integer_common_root_class r₁ r₂ s n₁ n₂ hrr hnmain₁ hnmain₂ C c a
    hCmain₁ hcmain₁ hCmain₂ hcmain₂
  have hp := sharedWFPhase_of_root_classes Δ q₁ q₂ r₁ r₂ s n₁ n₂ hΔ hq₁ hq₂
    C c a b₁ b₂ m₀ h hR hCaux₁ hcaux₁ hCaux₂ hcaux₂ hCbase hcbase hu₁ hu₂ hu₀ hnbase
  have href : ZMod.stdAddChar (((h * c : ℤ) : ZMod (Δ * q₁ * q₂ * (r₁ * r₂ * s)))) =
      Complex.exp (2 * Real.pi * Complex.I * ((h * a : ℤ) : ℂ) /
        (((Δ * (q₁ * r₁) * (q₂ * r₂) * s * n₁ : ℕ) : ℂ))) *
        Kloosterman.reciprocalPhase ((q₂ * r₂) * n₁) (h * a * t)
          (((Δ * (q₁ * r₁) * n₂ : ℕ) : ZMod ((q₂ * r₂) * n₁))) := by
    calc
      _ = ZMod.stdAddChar (((h * c : ℤ) : ZMod (Δ * (q₁ * r₁) * (q₂ * r₂) * s))) :=
        integerChar_modulus_eq _ _ (by ring) _
      _ = _ := by
        exact sharedCRTReciprocalRoot_character a t h Δ (q₁ * r₁) (q₂ * r₂) s n₁ n₂
          (NeZero.pos Δ) (NeZero.pos _) (NeZero.pos _) (NeZero.pos s) (NeZero.pos n₁) ht hcop
  rw [href] at hp
  exact hp

end

end Erdos287.PairPrimeMoment
