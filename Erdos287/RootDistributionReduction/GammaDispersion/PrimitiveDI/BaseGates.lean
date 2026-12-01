import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveCRT.PhaseSplit

namespace Erdos287.PairPrimeMoment

noncomputable section

structure PrimitiveBaseGates where
  leftModulus : ℕ
  rightModulus : ℕ
  leftCoefficient : ℕ
  rightCoefficient : ℕ
  left_ne_zero : leftModulus ≠ 0
  right_ne_zero : rightModulus ≠ 0

instance primitiveBaseGates_left_neZero (b : PrimitiveBaseGates) : NeZero b.leftModulus := ⟨b.left_ne_zero⟩
instance primitiveBaseGates_right_neZero (b : PrimitiveBaseGates) : NeZero b.rightModulus := ⟨b.right_ne_zero⟩

def PrimitiveBaseGates.period (b : PrimitiveBaseGates) : ℕ := Nat.lcm b.leftModulus b.rightModulus

def PrimitiveBaseGates.gate (b : PrimitiveBaseGates) (m n : ℕ) : Prop :=
  m.Coprime b.leftModulus ∧ n.Coprime b.rightModulus ∧
    longInverseResidue b.leftModulus b.leftCoefficient m ≡
      longInverseResidue b.rightModulus b.rightCoefficient n [MOD Nat.gcd b.leftModulus b.rightModulus]

def PrimitiveBaseGates.phase (b : PrimitiveBaseGates) (m n : ℕ) (h : ℤ) : ℂ :=
  pairedCRTPhase b.leftModulus b.rightModulus b.leftCoefficient b.rightCoefficient m n h

theorem longInverseResidue_eq_of_modEq (q c m k : ℕ) [NeZero q] (hm : m ≡ k [MOD q]) :
    longInverseResidue q c m = longInverseResidue q c k := by
  unfold longInverseResidue
  rw [(ZMod.natCast_eq_natCast_iff m k q).mpr hm]

theorem coprime_iff_of_modEq (q m k : ℕ) (hm : m ≡ k [MOD q]) :
    m.Coprime q ↔ k.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime,
    (ZMod.natCast_eq_natCast_iff m k q).mpr hm]

theorem pairedCRTPhase_eq_of_modEq (q₁ q₂ c₁ c₂ m n k l : ℕ) [NeZero q₁] [NeZero q₂]
    (hm : m ≡ k [MOD q₁]) (hn : n ≡ l [MOD q₂]) (h : ℤ) :
    pairedCRTPhase q₁ q₂ c₁ c₂ m n h = pairedCRTPhase q₁ q₂ c₁ c₂ k l h := by
  simp only [pairedCRTPhase, coprime_iff_of_modEq q₁ m k hm, coprime_iff_of_modEq q₂ n l hn,
    longInverseResidue_eq_of_modEq q₁ c₁ m k hm, longInverseResidue_eq_of_modEq q₂ c₂ n l hn]

theorem PrimitiveBaseGates.phase_eq_residues (b : PrimitiveBaseGates) (m n : ℕ) (h : ℤ) :
    b.phase m n h = b.phase (m % b.period) (n % b.period) h :=
  pairedCRTPhase_eq_of_modEq b.leftModulus b.rightModulus b.leftCoefficient b.rightCoefficient
    m n (m % b.period) (n % b.period)
    ((Nat.mod_modEq m b.period).symm.of_dvd (Nat.dvd_lcm_left b.leftModulus b.rightModulus))
    ((Nat.mod_modEq n b.period).symm.of_dvd (Nat.dvd_lcm_right b.leftModulus b.rightModulus)) h

theorem PrimitiveBaseGates.gate_eq_residues (b : PrimitiveBaseGates) (m n : ℕ) :
    b.gate m n ↔ b.gate (m % b.period) (n % b.period) := by
  have hm := (Nat.mod_modEq m b.period).symm.of_dvd (Nat.dvd_lcm_left b.leftModulus b.rightModulus)
  have hn := (Nat.mod_modEq n b.period).symm.of_dvd (Nat.dvd_lcm_right b.leftModulus b.rightModulus)
  simp only [PrimitiveBaseGates.gate, coprime_iff_of_modEq b.leftModulus m (m % b.period) hm,
    coprime_iff_of_modEq b.rightModulus n (n % b.period) hn,
    longInverseResidue_eq_of_modEq b.leftModulus b.leftCoefficient m (m % b.period) hm,
    longInverseResidue_eq_of_modEq b.rightModulus b.rightCoefficient n (n % b.period) hn]

theorem longInverseResidue_modEq_restrict (Q c m D k : ℕ) [NeZero Q] [NeZero D]
    (hD : D ∣ Q) (hm : m.Coprime Q) (hk : c ≡ k [MOD D]) :
    longInverseResidue Q c m ≡ longInverseResidue D k m [MOD D] := by
  rw [← ZMod.natCast_eq_natCast_iff,
    longInverseResidue_cast_of_dvd Q c m D hD hm,
    (ZMod.natCast_eq_natCast_iff c k D).mpr hk]
  simp only [longInverseResidue, ZMod.natCast_zmod_val]

theorem inverseCompatibility_iff_base (Q₁ Q₂ c₁ c₂ m n : ℕ) [NeZero Q₁] [NeZero Q₂]
    (b : PrimitiveBaseGates) (hD₁ : b.leftModulus ∣ Q₁) (hD₂ : b.rightModulus ∣ Q₂)
    (hg : Nat.gcd Q₁ Q₂ = Nat.gcd b.leftModulus b.rightModulus)
    (hk₁ : c₁ ≡ b.leftCoefficient [MOD b.leftModulus])
    (hk₂ : c₂ ≡ b.rightCoefficient [MOD b.rightModulus])
    (hm : m.Coprime Q₁) (hn : n.Coprime Q₂) :
    (longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂]) ↔
      longInverseResidue b.leftModulus b.leftCoefficient m ≡
        longInverseResidue b.rightModulus b.rightCoefficient n [MOD Nat.gcd b.leftModulus b.rightModulus] := by
  rw [hg]
  have h₁ := (longInverseResidue_modEq_restrict Q₁ c₁ m b.leftModulus b.leftCoefficient hD₁ hm hk₁).of_dvd
    (Nat.gcd_dvd_left b.leftModulus b.rightModulus)
  have h₂ := (longInverseResidue_modEq_restrict Q₂ c₂ n b.rightModulus b.rightCoefficient hD₂ hn hk₂).of_dvd
    (Nat.gcd_dvd_right b.leftModulus b.rightModulus)
  exact ⟨fun h ↦ h₁.symm.trans (h.trans h₂), fun h ↦ h₁.trans (h.trans h₂.symm)⟩

theorem inverseSupport_iff_baseGate (Q₁ Q₂ c₁ c₂ U V m n : ℕ) [NeZero Q₁] [NeZero Q₂]
    (b : PrimitiveBaseGates) (hQ₁ : Q₁ = b.leftModulus * U) (hQ₂ : Q₂ = b.rightModulus * V)
    (hg : Nat.gcd Q₁ Q₂ = Nat.gcd b.leftModulus b.rightModulus)
    (hk₁ : c₁ ≡ b.leftCoefficient [MOD b.leftModulus])
    (hk₂ : c₂ ≡ b.rightCoefficient [MOD b.rightModulus]) :
    ((m.Coprime Q₁ ∧ n.Coprime Q₂) ∧
      longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂]) ↔
      b.gate m n ∧ m.Coprime U ∧ n.Coprime V := by
  have hD₁ : b.leftModulus ∣ Q₁ := by rw [hQ₁]; exact dvd_mul_right b.leftModulus U
  have hD₂ : b.rightModulus ∣ Q₂ := by rw [hQ₂]; exact dvd_mul_right b.rightModulus V
  constructor
  · rintro ⟨⟨hm, hn⟩, hc⟩
    have hm' : m.Coprime b.leftModulus ∧ m.Coprime U := by
      rwa [hQ₁, Nat.coprime_mul_iff_right] at hm
    have hn' : n.Coprime b.rightModulus ∧ n.Coprime V := by
      rwa [hQ₂, Nat.coprime_mul_iff_right] at hn
    exact ⟨⟨hm'.1, hn'.1,
      (inverseCompatibility_iff_base Q₁ Q₂ c₁ c₂ m n b hD₁ hD₂ hg hk₁ hk₂ hm hn).mp hc⟩, hm'.2, hn'.2⟩
  · rintro ⟨⟨hmB, hnB, hc⟩, hmU, hnV⟩
    have hm : m.Coprime Q₁ := by rw [hQ₁]; exact hmB.mul_right hmU
    have hn : n.Coprime Q₂ := by rw [hQ₂]; exact hnB.mul_right hnV
    exact ⟨⟨hm, hn⟩,
      (inverseCompatibility_iff_base Q₁ Q₂ c₁ c₂ m n b hD₁ hD₂ hg hk₁ hk₂ hm hn).mpr hc⟩

end

end Erdos287.PairPrimeMoment
