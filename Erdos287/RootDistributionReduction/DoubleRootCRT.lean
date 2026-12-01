import Erdos287.RootDistributionReduction.CanonicalRootUnits

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

def longInverseResidue (Q c v : ℕ) [NeZero Q] : ℕ :=
  ((c : ZMod Q) * (v : ZMod Q)⁻¹).val

theorem int_product_long_residue (Q c v : ℕ) [NeZero Q] (hc : c.Coprime Q) (u : ℤ) :
    (u : ZMod Q) * (v : ZMod Q) = (c : ZMod Q) ↔
      v.Coprime Q ∧ u ≡ (longInverseResidue Q c v : ℤ) [ZMOD Q] := by
  have hcu := (ZMod.isUnit_iff_coprime c Q).mpr hc
  constructor
  · intro h
    have hvu : IsUnit (v : ZMod Q) := isUnit_of_mul_isUnit_right (h.symm ▸ hcu)
    have huv : (u : ZMod Q) = (c : ZMod Q) * (v : ZMod Q)⁻¹ := by
      calc
        _ = (u : ZMod Q) * ((v : ZMod Q) * (v : ZMod Q)⁻¹) := by rw [ZMod.mul_inv_of_unit _ hvu, mul_one]
        _ = _ := by rw [← mul_assoc, h]
    refine ⟨(ZMod.isUnit_iff_coprime v Q).mp hvu, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa only [longInverseResidue, Int.cast_natCast, ZMod.natCast_zmod_val] using huv
  · rintro ⟨hv, hu⟩
    have hvu := (ZMod.isUnit_iff_coprime v Q).mpr hv
    rw [← ZMod.intCast_eq_intCast_iff] at hu
    simp only [longInverseResidue, Int.cast_natCast, ZMod.natCast_zmod_val] at hu
    rw [hu, mul_assoc, ZMod.inv_mul_of_unit _ hvu, mul_one]

def mergedRootResidue (q₁ q₂ a₁ a₂ : ℕ) (h : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]) : ℕ :=
  (Nat.chineseRemainder' h).val

theorem mergedRootResidue_spec (q₁ q₂ a₁ a₂ : ℕ) (h : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]) :
    mergedRootResidue q₁ q₂ a₁ a₂ h ≡ a₁ [MOD q₁] ∧
      mergedRootResidue q₁ q₂ a₁ a₂ h ≡ a₂ [MOD q₂] :=
  (Nat.chineseRemainder' h).property

theorem double_root_compatibility {q₁ q₂ a₁ a₂ : ℕ} {u : ℤ}
    (h₁ : u ≡ (a₁ : ℤ) [ZMOD q₁]) (h₂ : u ≡ (a₂ : ℤ) [ZMOD q₂]) :
    a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂] := by
  have hd₁ : (Nat.gcd q₁ q₂ : ℤ) ∣ q₁ := by exact_mod_cast Nat.gcd_dvd_left q₁ q₂
  have hd₂ : (Nat.gcd q₁ q₂ : ℤ) ∣ q₂ := by exact_mod_cast Nat.gcd_dvd_right q₁ q₂
  exact Int.natCast_modEq_iff.mp ((h₁.of_dvd hd₁).symm.trans (h₂.of_dvd hd₂))

theorem double_root_lcm_class (q₁ q₂ a₁ a₂ : ℕ) (h : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]) (u : ℤ) :
    (u ≡ (a₁ : ℤ) [ZMOD q₁] ∧ u ≡ (a₂ : ℤ) [ZMOD q₂]) ↔
      u ≡ (mergedRootResidue q₁ q₂ a₁ a₂ h : ℤ) [ZMOD Nat.lcm q₁ q₂] := by
  have hs := mergedRootResidue_spec q₁ q₂ a₁ a₂ h
  have hs₁ : (mergedRootResidue q₁ q₂ a₁ a₂ h : ℤ) ≡ a₁ [ZMOD q₁] := Int.natCast_modEq_iff.mpr hs.1
  have hs₂ : (mergedRootResidue q₁ q₂ a₁ a₂ h : ℤ) ≡ a₂ [ZMOD q₂] := Int.natCast_modEq_iff.mpr hs.2
  constructor
  · rintro ⟨h₁, h₂⟩
    have hd₁ := Int.natCast_dvd.mp (h₁.trans hs₁.symm).dvd
    have hd₂ := Int.natCast_dvd.mp (h₂.trans hs₂.symm).dvd
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (Nat.lcm_dvd hd₁ hd₂))
  · intro hu
    exact ⟨(hu.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q₁ q₂)).trans hs₁,
      (hu.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q₁ q₂)).trans hs₂⟩

theorem double_root_indicator (q₁ q₂ a₁ a₂ : ℕ) (u : ℤ) (z : ℂ) :
    (if u ≡ (a₁ : ℤ) [ZMOD q₁] ∧ u ≡ (a₂ : ℤ) [ZMOD q₂] then z else 0) =
      if h : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂] then
        (if u ≡ (mergedRootResidue q₁ q₂ a₁ a₂ h : ℤ) [ZMOD Nat.lcm q₁ q₂] then z else 0) else 0 := by
  classical
  by_cases h : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]
  · rw [dite_eq_left h]
    simp only [double_root_lcm_class q₁ q₂ a₁ a₂ h u]
  · rw [dite_eq_right h]
    exact ite_eq_right (fun hu ↦ h (double_root_compatibility hu.1 hu.2))

/-- Both actual canonical product congruences become one long residue class,
with their complete gcd compatibility test retained exactly. -/
theorem double_product_indicator (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (u : ℤ) (z : ℂ) :
    (if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ : ZMod q₁) ∧
      (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ : ZMod q₂) then z else 0) =
      if v₁.Coprime q₁ ∧ v₂.Coprime q₂ then
        if h : longInverseResidue q₁ c₁ v₁ ≡ longInverseResidue q₂ c₂ v₂ [MOD Nat.gcd q₁ q₂] then
          (if u ≡ (mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ v₁) (longInverseResidue q₂ c₂ v₂) h : ℤ)
            [ZMOD Nat.lcm q₁ q₂] then z else 0) else 0 else 0 := by
  classical
  simp only [int_product_long_residue q₁ c₁ v₁ hc₁ u, int_product_long_residue q₂ c₂ v₂ hc₂ u]
  by_cases hv : v₁.Coprime q₁ ∧ v₂.Coprime q₂
  · rw [ite_eq_left hv]
    have heq : ((v₁.Coprime q₁ ∧ u ≡ (longInverseResidue q₁ c₁ v₁ : ℤ) [ZMOD q₁]) ∧
        (v₂.Coprime q₂ ∧ u ≡ (longInverseResidue q₂ c₂ v₂ : ℤ) [ZMOD q₂])) ↔
        (u ≡ (longInverseResidue q₁ c₁ v₁ : ℤ) [ZMOD q₁] ∧ u ≡ (longInverseResidue q₂ c₂ v₂ : ℤ) [ZMOD q₂]) := by
      constructor
      · intro h
        exact ⟨h.1.2, h.2.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨hv.1, h₁⟩, ⟨hv.2, h₂⟩⟩
    simp only [heq]
    exact double_root_indicator _ _ _ _ u z
  · rw [ite_eq_right hv]
    exact ite_eq_right (fun h ↦ hv ⟨h.1.1, h.2.1⟩)

end

end Erdos287.PairPrimeMoment
