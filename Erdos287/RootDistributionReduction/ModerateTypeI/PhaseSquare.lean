import Erdos287.RootDistributionReduction.ModerateTypeI.CanonicalPhases

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem reciprocalPhase_lift (q Q : ℕ) [NeZero q] [NeZero Q] (hqQ : q ∣ Q)
    (d : ℤ) (v : ℕ) (hv : v.Coprime Q) :
    Kloosterman.reciprocalPhase q d (v : ZMod q) =
      Kloosterman.reciprocalPhase Q ((Q / q : ℕ) * d) (v : ZMod Q) := by
  have hvQ := (ZMod.isUnit_iff_coprime v Q).mpr hv
  have hvq := (ZMod.isUnit_iff_coprime v q).mpr (hv.of_dvd_right hqQ)
  let f := ZMod.castHom hqQ (ZMod q)
  have hinv : f ((v : ZMod Q)⁻¹) = (v : ZMod q)⁻¹ := by
    rw [Kloosterman.zmod_map_inv_of_isUnit f hvQ, map_natCast]
  have he := stdAddChar_reduction q Q hqQ d ((v : ZMod Q)⁻¹)
  rw [hinv] at he
  simpa only [Kloosterman.reciprocalPhase, hvQ, hvq, ite_true,
    Int.cast_mul, Int.cast_natCast] using he

/-- The squared first-Poisson phase is valid with overlapping outer moduli. -/
theorem reciprocalPhase_cross_moduli (q₁ q₂ Q : ℕ) [NeZero q₁] [NeZero q₂] [NeZero Q]
    (h₁ : q₁ ∣ Q) (h₂ : q₂ ∣ Q) (d₁ d₂ : ℤ) (v : ℕ) (hv : v.Coprime Q) :
    Kloosterman.reciprocalPhase q₁ d₁ (v : ZMod q₁) *
        star (Kloosterman.reciprocalPhase q₂ d₂ (v : ZMod q₂)) =
      Kloosterman.reciprocalPhase Q (((Q / q₁ : ℕ) : ℤ) * d₁ - (Q / q₂ : ℕ) * d₂)
        (v : ZMod Q) := by
  have hvQ := (ZMod.isUnit_iff_coprime v Q).mpr hv
  rw [reciprocalPhase_lift q₁ Q h₁ d₁ v hv, reciprocalPhase_lift q₂ Q h₂ d₂ v hv]
  simp only [Kloosterman.reciprocalPhase, hvQ, ite_true]
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

theorem reciprocalPhase_typeI_square (r₁ r₂ s : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hs : 0 < s) (A h₁ h₂ : ℤ) (v : ℕ) (hv : v.Coprime (r₁ * r₂ * s)) :
    letI : NeZero (r₁ * s) := ⟨(Nat.mul_pos hr₁ hs).ne'⟩
    letI : NeZero (r₂ * s) := ⟨(Nat.mul_pos hr₂ hs).ne'⟩
    letI : NeZero (r₁ * r₂ * s) := ⟨(Nat.mul_pos (Nat.mul_pos hr₁ hr₂) hs).ne'⟩
    Kloosterman.reciprocalPhase (r₁ * s) (A * h₁) (v : ZMod (r₁ * s)) *
        star (Kloosterman.reciprocalPhase (r₂ * s) (A * h₂) (v : ZMod (r₂ * s))) =
      Kloosterman.reciprocalPhase (r₁ * r₂ * s) (A * (h₁ * r₂ - h₂ * r₁))
        (v : ZMod (r₁ * r₂ * s)) := by
  letI : NeZero (r₁ * s) := ⟨(Nat.mul_pos hr₁ hs).ne'⟩
  letI : NeZero (r₂ * s) := ⟨(Nat.mul_pos hr₂ hs).ne'⟩
  letI : NeZero (r₁ * r₂ * s) := ⟨(Nat.mul_pos (Nat.mul_pos hr₁ hr₂) hs).ne'⟩
  have hd₁ : r₁ * s ∣ r₁ * r₂ * s := ⟨r₂, by ring⟩
  have hd₂ : r₂ * s ∣ r₁ * r₂ * s := ⟨r₁, by ring⟩
  have hdiv₁ : r₁ * r₂ * s / (r₁ * s) = r₂ := by
    rw [show r₁ * r₂ * s = r₂ * (r₁ * s) by ring, Nat.mul_div_cancel r₂ (Nat.mul_pos hr₁ hs)]
  have hdiv₂ : r₁ * r₂ * s / (r₂ * s) = r₁ := by
    rw [show r₁ * r₂ * s = r₁ * (r₂ * s) by ring, Nat.mul_div_cancel r₁ (Nat.mul_pos hr₂ hs)]
  rw [reciprocalPhase_cross_moduli (r₁ * s) (r₂ * s) (r₁ * r₂ * s) hd₁ hd₂ (A * h₁) (A * h₂) v hv,
    hdiv₁, hdiv₂]
  congr 1
  ring

end

end Erdos287.PairPrimeMoment
