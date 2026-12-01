import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CorrectionRoot
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Normalizer

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem zmod_root_difference_correction (q M n : ℕ) (C c b a : ℤ)
    (hC : (C : ZMod q) * (n : ZMod q) = (b : ZMod q))
    (hc : (c : ZMod q) * (n : ZMod q) = (a : ZMod q))
    (hu : IsUnit (((M * n : ℕ) : ZMod q))) :
    ((C - c : ℤ) : ZMod q) = (M : ZMod q) *
      (((b - a : ℤ) : ZMod q) * (((M * n : ℕ) : ZMod q))⁻¹) := by
  have he : ((C - c : ℤ) : ZMod q) * (n : ZMod q) = ((b - a : ℤ) : ZMod q) := by
    push_cast
    linear_combination hC - hc
  have hi := ZMod.mul_inv_of_unit (((M * n : ℕ) : ZMod q)) hu
  push_cast at hi
  simp only [Nat.cast_mul]
  linear_combination (M : ZMod q) * ((M : ZMod q) * (n : ZMod q))⁻¹ * he -
    ((C - c : ℤ) : ZMod q) * hi

theorem sharedWFPhase_of_root_classes (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₁] [NeZero r₂] [NeZero s]
    (hΔ : Δ.Coprime (q₁ * (q₂ * (r₁ * r₂ * s))))
    (hq₁ : q₁.Coprime (q₂ * (r₁ * r₂ * s))) (hq₂ : q₂.Coprime (r₁ * r₂ * s))
    (C c a b₁ b₂ m₀ h : ℤ)
    (hR : (C : ZMod (r₁ * r₂ * s)) = (c : ZMod (r₁ * r₂ * s)))
    (hC₁ : (C : ZMod q₁) * (n₁ : ZMod q₁) = (b₁ : ZMod q₁))
    (hc₁ : (c : ZMod q₁) * (n₁ : ZMod q₁) = (a : ZMod q₁))
    (hC₂ : (C : ZMod q₂) * (n₂ : ZMod q₂) = (b₂ : ZMod q₂))
    (hc₂ : (c : ZMod q₂) * (n₂ : ZMod q₂) = (a : ZMod q₂))
    (hC₀ : (C : ZMod Δ) = (m₀ : ZMod Δ))
    (hc₀ : (c : ZMod Δ) * (n₁ : ZMod Δ) = (a : ZMod Δ))
    (hu₁ : IsUnit (((Δ * q₂ * (r₁ * r₂ * s) * n₁ : ℕ) : ZMod q₁)))
    (hu₂ : IsUnit (((Δ * q₁ * (r₁ * r₂ * s) * n₂ : ℕ) : ZMod q₂)))
    (hu₀ : IsUnit (((q₁ * q₂ * (r₁ * r₂ * s) : ℕ) : ZMod Δ)))
    (hn₁ : IsUnit (n₁ : ZMod Δ)) :
    ZMod.stdAddChar (((h * C : ℤ) : ZMod (Δ * q₁ * q₂ * (r₁ * r₂ * s)))) =
      ZMod.stdAddChar (((h * c : ℤ) : ZMod (Δ * q₁ * q₂ * (r₁ * r₂ * s)))) *
        sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h s n₂ := by
  let M₁ := Δ * q₂ * (r₁ * r₂ * s)
  let M₂ := Δ * q₁ * (r₁ * r₂ * s)
  let M₀ := q₁ * q₂ * (r₁ * r₂ * s)
  let x₁ : ZMod q₁ := ((b₁ - a : ℤ) : ZMod q₁) * (((M₁ * n₁ : ℕ) : ZMod q₁))⁻¹
  let x₂ : ZMod q₂ := ((b₂ - a : ℤ) : ZMod q₂) * (((M₂ * n₂ : ℕ) : ZMod q₂))⁻¹
  let x₀ : ZMod Δ := ((m₀ : ZMod Δ) - (a : ZMod Δ) * (n₁ : ZMod Δ)⁻¹) * (M₀ : ZMod Δ)⁻¹
  have hc₀' : (c : ZMod Δ) = (a : ZMod Δ) * (n₁ : ZMod Δ)⁻¹ := by
    calc
      _ = (c : ZMod Δ) * ((n₁ : ZMod Δ) * (n₁ : ZMod Δ)⁻¹) := by
        rw [ZMod.mul_inv_of_unit _ hn₁, mul_one]
      _ = ((c : ZMod Δ) * (n₁ : ZMod Δ)) * (n₁ : ZMod Δ)⁻¹ := by ring
      _ = _ := by rw [hc₀]
  have he₀ : ((C - c : ℤ) : ZMod Δ) = (M₀ : ZMod Δ) * x₀ := by
    simp only [x₀, Int.cast_sub, hC₀, hc₀']
    calc
      _ = ((m₀ : ZMod Δ) - (a : ZMod Δ) * (n₁ : ZMod Δ)⁻¹) *
          ((M₀ : ZMod Δ) * (M₀ : ZMod Δ)⁻¹) := by rw [ZMod.mul_inv_of_unit _ hu₀, mul_one]
      _ = _ := by ring
  have he := stdAddChar_correction_root Δ q₁ q₂ (r₁ * r₂ * s) hΔ hq₁ hq₂ C c h x₁ x₂ x₀ hR
    (zmod_root_difference_correction q₁ M₁ n₁ C c b₁ a hC₁ hc₁ hu₁)
    (zmod_root_difference_correction q₂ M₂ n₂ C c b₂ a hC₂ hc₂ hu₂) he₀
  simpa only [sharedWFRootCorrection, x₁, x₂, x₀, M₁, M₂, M₀,
    Int.cast_mul, Int.cast_sub, Nat.mul_assoc, mul_assoc] using he

end

end Erdos287.PairPrimeMoment
