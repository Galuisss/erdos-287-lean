import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Dilation
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootCorrection

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem stdAddChar_complement_factor (L q M : ℕ) [NeZero L] [NeZero q] [NeZero M]
    (hL : L = M * q) (h : ℤ) (x : ZMod q) :
    ZMod.stdAddChar ((h : ZMod L) * ((M * x.val : ℕ) : ZMod L)) =
      ZMod.stdAddChar ((h : ZMod q) * x) := by
  subst L
  simpa only [ZMod.natCast_zmod_val] using stdAddChar_dilate_root M q h x.val

theorem stdAddChar_three_correction_lifts (L q₁ q₂ Δ M₁ M₂ M₀ : ℕ)
    [NeZero L] [NeZero q₁] [NeZero q₂] [NeZero Δ] [NeZero M₁] [NeZero M₂] [NeZero M₀]
    (h₁ : L = M₁ * q₁) (h₂ : L = M₂ * q₂) (h₀ : L = M₀ * Δ)
    (h c : ℤ) (x₁ : ZMod q₁) (x₂ : ZMod q₂) (x₀ : ZMod Δ) :
    ZMod.stdAddChar (((h * (c + ((M₁ * x₁.val : ℕ) : ℤ) +
        ((M₂ * x₂.val : ℕ) : ℤ) + ((M₀ * x₀.val : ℕ) : ℤ)) : ℤ) : ZMod L)) =
      ZMod.stdAddChar (((h * c : ℤ) : ZMod L)) *
        ZMod.stdAddChar ((h : ZMod q₁) * x₁) *
        ZMod.stdAddChar ((h : ZMod q₂) * x₂) *
        ZMod.stdAddChar ((h : ZMod Δ) * x₀) := by
  have he : (((h * (c + ((M₁ * x₁.val : ℕ) : ℤ) +
        ((M₂ * x₂.val : ℕ) : ℤ) + ((M₀ * x₀.val : ℕ) : ℤ)) : ℤ) : ZMod L)) =
      (((h * c : ℤ) : ZMod L)) +
        (h : ZMod L) * ((M₁ * x₁.val : ℕ) : ZMod L) +
        (h : ZMod L) * ((M₂ * x₂.val : ℕ) : ZMod L) +
        (h : ZMod L) * ((M₀ * x₀.val : ℕ) : ZMod L) := by
    push_cast
    ring
  rw [he]
  simp only [AddChar.map_add_eq_mul]
  rw [stdAddChar_complement_factor L q₁ M₁ h₁ h x₁,
    stdAddChar_complement_factor L q₂ M₂ h₂ h x₂,
    stdAddChar_complement_factor L Δ M₀ h₀ h x₀]

end

end Erdos287.PairPrimeMoment
