import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.BaseGates

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

theorem sharedWF_inverseCompatibility_short (Q₁ Q₂ c₁ c₂ m n s : ℕ) [NeZero Q₁] [NeZero Q₂]
    (hs₁ : s ∣ Q₁) (hs₂ : s ∣ Q₂) (hm : m.Coprime Q₁) (hn : n.Coprime Q₂)
    (hc : c₁ ≡ c₂ [MOD s]) (hgap : m ≡ n [MOD s]) :
    longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD s] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ s).mp
  rw [longInverseResidue_cast_of_dvd Q₁ c₁ m s hs₁ hm,
    longInverseResidue_cast_of_dvd Q₂ c₂ n s hs₂ hn,
    (ZMod.natCast_eq_natCast_iff c₁ c₂ s).mpr hc,
    (ZMod.natCast_eq_natCast_iff m n s).mpr hgap]

theorem sharedWF_inverseCompatibility_base (Q₁ Q₂ c₁ c₂ m n B s : ℕ) [NeZero Q₁] [NeZero Q₂]
    (hg : Nat.gcd Q₁ Q₂ = B * s) (hBs : B.Coprime s)
    (hs₁ : s ∣ Q₁) (hs₂ : s ∣ Q₂) (hm : m.Coprime Q₁) (hn : n.Coprime Q₂)
    (hc : c₁ ≡ c₂ [MOD s]) (hgap : m ≡ n [MOD s]) :
    (longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂]) ↔
      longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD B] := by
  rw [hg]
  constructor
  · exact fun h ↦ h.of_dvd (dvd_mul_right B s)
  · exact fun h ↦ (Nat.modEq_and_modEq_iff_modEq_mul hBs).mp
      ⟨h, sharedWF_inverseCompatibility_short Q₁ Q₂ c₁ c₂ m n s hs₁ hs₂ hm hn hc hgap⟩

theorem sharedWF_inverseCompatibility_reduced_base (Q₁ Q₂ c₁ c₂ m n B s : ℕ)
    [NeZero Q₁] [NeZero Q₂] [NeZero B]
    (hg : Nat.gcd Q₁ Q₂ = B * s) (hBs : B.Coprime s)
    (hs₁ : s ∣ Q₁) (hs₂ : s ∣ Q₂) (hB₁ : B ∣ Q₁) (hB₂ : B ∣ Q₂)
    (k₁ k₂ : ℕ) (hk₁ : c₁ ≡ k₁ [MOD B]) (hk₂ : c₂ ≡ k₂ [MOD B])
    (hm : m.Coprime Q₁) (hn : n.Coprime Q₂) (hc : c₁ ≡ c₂ [MOD s]) (hgap : m ≡ n [MOD s]) :
    (longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂]) ↔
      longInverseResidue B k₁ m ≡ longInverseResidue B k₂ n [MOD B] := by
  rw [sharedWF_inverseCompatibility_base Q₁ Q₂ c₁ c₂ m n B s hg hBs hs₁ hs₂ hm hn hc hgap]
  have h₁ := longInverseResidue_modEq_restrict Q₁ c₁ m B k₁ hB₁ hm hk₁
  have h₂ := longInverseResidue_modEq_restrict Q₂ c₂ n B k₂ hB₂ hn hk₂
  exact ⟨fun h ↦ h₁.symm.trans (h.trans h₂), fun h ↦ h₁.trans (h.trans h₂.symm)⟩

end

end Erdos287.PairPrimeMoment
