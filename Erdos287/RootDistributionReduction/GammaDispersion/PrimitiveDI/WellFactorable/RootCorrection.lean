import Erdos287.Kloosterman.CRT

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

def sharedWFRootCorrection (Δ q₁ q₂ r₁ r₂ n₁ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ h : ℤ) (s n₂ : ℕ) : ℂ :=
  ZMod.stdAddChar (((h * (b₁ - a) : ℤ) : ZMod q₁) *
      (((Δ * q₂ * r₁ * r₂ * s * n₁ : ℕ) : ZMod q₁))⁻¹) *
    ZMod.stdAddChar (((h * (b₂ - a) : ℤ) : ZMod q₂) *
      (((Δ * q₁ * r₁ * r₂ * s * n₂ : ℕ) : ZMod q₂))⁻¹) *
    ZMod.stdAddChar ((h : ZMod Δ) *
      ((m₀ : ZMod Δ) - (a : ZMod Δ) * (n₁ : ZMod Δ)⁻¹) *
        (((q₁ * q₂ * r₁ * r₂ * s : ℕ) : ZMod Δ))⁻¹)

theorem sharedWFRootCorrection_norm (Δ q₁ q₂ r₁ r₂ n₁ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (a b₁ b₂ m₀ h : ℤ) (s n₂ : ℕ) :
    ‖sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h s n₂‖ = 1 := by
  simp only [sharedWFRootCorrection, norm_mul, Kloosterman.stdAddChar_norm, one_mul]

theorem sharedWFRootCorrection_congr (Δ q₁ q₂ r₁ r₂ n₁ D : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (hΔ : Δ ∣ D) (hq₁ : q₁ ∣ D) (hq₂ : q₂ ∣ D)
    (a b₁ b₂ m₀ h h' : ℤ) (s s' n₂ n₂' : ℕ)
    (hh : (h : ZMod D) = (h' : ZMod D))
    (hs : (s : ZMod D) = (s' : ZMod D)) (hn : (n₂ : ZMod D) = (n₂' : ZMod D)) :
    sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h s n₂ =
      sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h' s' n₂' := by
  have hi (d : ℕ) (hd : d ∣ D) : (h : ZMod d) = (h' : ZMod d) := by
    simpa only [map_intCast] using congrArg (ZMod.castHom hd (ZMod d)) hh
  have hn' : (n₂ : ZMod q₂) = (n₂' : ZMod q₂) := by
    simpa only [map_natCast] using congrArg (ZMod.castHom hq₂ (ZMod q₂)) hn
  have hs' (d : ℕ) (hd : d ∣ D) : (s : ZMod d) = (s' : ZMod d) := by
    simpa only [map_natCast] using congrArg (ZMod.castHom hd (ZMod d)) hs
  simp only [sharedWFRootCorrection, Nat.cast_mul, Int.cast_mul, Int.cast_sub,
    hi Δ hΔ, hi q₁ hq₁, hi q₂ hq₂, hs' Δ hΔ, hs' q₁ hq₁, hs' q₂ hq₂, hn']

end

end Erdos287.PairPrimeMoment
