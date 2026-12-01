import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CorrectionLift

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem intModEq_mul_of_coprime_nat (m n : ℕ) (hmn : m.Coprime n) (a b : ℤ)
    (hm : a ≡ b [ZMOD m]) (hn : a ≡ b [ZMOD n]) : a ≡ b [ZMOD ((m * n : ℕ) : ℤ)] := by
  have hh : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using hmn
  simpa only [Nat.cast_mul] using (Int.modEq_and_modEq_iff_modEq_mul hh).mp ⟨hm, hn⟩

theorem stdAddChar_correction_root (Δ q₁ q₂ R : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero R]
    (hΔ : Δ.Coprime (q₁ * (q₂ * R))) (hq₁ : q₁.Coprime (q₂ * R)) (hq₂ : q₂.Coprime R)
    (C c h : ℤ) (x₁ : ZMod q₁) (x₂ : ZMod q₂) (x₀ : ZMod Δ)
    (hR : (C : ZMod R) = (c : ZMod R))
    (h₁ : ((C - c : ℤ) : ZMod q₁) = (((Δ * q₂ * R : ℕ) : ZMod q₁)) * x₁)
    (h₂ : ((C - c : ℤ) : ZMod q₂) = (((Δ * q₁ * R : ℕ) : ZMod q₂)) * x₂)
    (h₀ : ((C - c : ℤ) : ZMod Δ) = (((q₁ * q₂ * R : ℕ) : ZMod Δ)) * x₀) :
    ZMod.stdAddChar (((h * C : ℤ) : ZMod (Δ * q₁ * q₂ * R))) =
      ZMod.stdAddChar (((h * c : ℤ) : ZMod (Δ * q₁ * q₂ * R))) *
        ZMod.stdAddChar ((h : ZMod q₁) * x₁) *
        ZMod.stdAddChar ((h : ZMod q₂) * x₂) *
        ZMod.stdAddChar ((h : ZMod Δ) * x₀) := by
  let C' : ℤ := c + ((Δ * q₂ * R * x₁.val : ℕ) : ℤ) +
    ((Δ * q₁ * R * x₂.val : ℕ) : ℤ) + ((q₁ * q₂ * R * x₀.val : ℕ) : ℤ)
  have e₁ : (C : ZMod q₁) = (C' : ZMod q₁) := by
    simp only [C', Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
      ZMod.natCast_zmod_val, mul_zero, zero_mul, add_zero]
    push_cast at h₁
    linear_combination h₁
  have e₂ : (C : ZMod q₂) = (C' : ZMod q₂) := by
    simp only [C', Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
      ZMod.natCast_zmod_val, mul_zero, zero_mul, add_zero, zero_add]
    push_cast at h₂
    linear_combination h₂
  have e₀ : (C : ZMod Δ) = (C' : ZMod Δ) := by
    simp only [C', Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
      ZMod.natCast_zmod_val, mul_zero, zero_mul, add_zero, zero_add]
    push_cast at h₀
    linear_combination h₀
  have eR : (C : ZMod R) = (C' : ZMod R) := by
    simpa only [C', Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, zero_mul, add_zero] using hR
  have hqR := intModEq_mul_of_coprime_nat q₂ R hq₂ C C'
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp e₂) ((ZMod.intCast_eq_intCast_iff _ _ _).mp eR)
  have hqqR := intModEq_mul_of_coprime_nat q₁ (q₂ * R) hq₁ C C'
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp e₁) hqR
  have hall := intModEq_mul_of_coprime_nat Δ (q₁ * (q₂ * R)) hΔ C C'
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp e₀) hqqR
  have eL : (C : ZMod (Δ * q₁ * q₂ * R)) = (C' : ZMod (Δ * q₁ * q₂ * R)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa only [Nat.mul_assoc] using hall)
  calc
    _ = ZMod.stdAddChar (((h * C' : ℤ) : ZMod (Δ * q₁ * q₂ * R))) := by
      simp only [Int.cast_mul, eL]
    _ = _ := stdAddChar_three_correction_lifts (Δ * q₁ * q₂ * R) q₁ q₂ Δ
      (Δ * q₂ * R) (Δ * q₁ * R) (q₁ * q₂ * R) (by ring) (by ring) (by ring) h c x₁ x₂ x₀

end

end Erdos287.PairPrimeMoment
