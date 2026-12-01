import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.BaseGates

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local instance] lcmNeZero

instance primitiveBaseGates_period_neZero (b : PrimitiveBaseGates) : NeZero b.period :=
  ⟨Nat.lcm_ne_zero b.left_ne_zero b.right_ne_zero⟩

theorem pairedCRTPhase_zero_of_not_support (Q₁ Q₂ c₁ c₂ m n : ℕ) [NeZero Q₁] [NeZero Q₂]
    (hs : ¬ ((m.Coprime Q₁ ∧ n.Coprime Q₂) ∧
      longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])) (h : ℤ) :
    pairedCRTPhase Q₁ Q₂ c₁ c₂ m n h = 0 := by
  unfold pairedCRTPhase
  split_ifs with hu hc
  · exact (hs ⟨hu, hc⟩).elim
  all_goals rfl

theorem PrimitiveBaseGates.phase_zero_of_not_gate (b : PrimitiveBaseGates) (m n : ℕ)
    (hb : ¬ b.gate m n) (h : ℤ) : b.phase m n h = 0 :=
  pairedCRTPhase_zero_of_not_support b.leftModulus b.rightModulus b.leftCoefficient b.rightCoefficient m n
    (fun hs ↦ hb ⟨hs.1.1, hs.1.2, hs.2⟩) h

theorem pairedCRTPhase_eq_base_reciprocals_of_support
    (Q₁ Q₂ c₁ c₂ U V m n : ℕ) [NeZero Q₁] [NeZero Q₂] [NeZero U] [NeZero V]
    (b : PrimitiveBaseGates)
    (hQ₁ : Q₁ = b.leftModulus * U) (hQ₂ : Q₂ = b.rightModulus * V)
    (hperiod : Nat.lcm Q₁ Q₂ = b.period * (U * V))
    (hg : Nat.gcd Q₁ Q₂ = Nat.gcd b.leftModulus b.rightModulus)
    (hB : b.period.Coprime (U * V)) (hUV : U.Coprime V)
    (hk₁ : c₁ ≡ b.leftCoefficient [MOD b.leftModulus])
    (hk₂ : c₂ ≡ b.rightCoefficient [MOD b.rightModulus])
    (hm : m.Coprime Q₁) (hn : n.Coprime Q₂)
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂]) (h : ℤ) :
    pairedCRTPhase Q₁ Q₂ c₁ c₂ m n h =
      b.phase m n (h * b.period.gcdB (U * V)) *
        Kloosterman.reciprocalPhase U (h * b.period.gcdA (U * V) * U.gcdB V * c₁) (m : ZMod U) *
        Kloosterman.reciprocalPhase V (h * b.period.gcdA (U * V) * U.gcdA V * c₂) (n : ZMod V) := by
  have hD₁ : b.leftModulus ∣ Q₁ := by rw [hQ₁]; exact dvd_mul_right b.leftModulus U
  have hD₂ : b.rightModulus ∣ Q₂ := by rw [hQ₂]; exact dvd_mul_right b.rightModulus V
  have hU : U ∣ Q₁ := by rw [hQ₁]; exact dvd_mul_left U b.leftModulus
  have hV : V ∣ Q₂ := by rw [hQ₂]; exact dvd_mul_left V b.rightModulus
  have hcomp := (inverseCompatibility_iff_base Q₁ Q₂ c₁ c₂ m n b hD₁ hD₂ hg hk₁ hk₂ hm hn).mp hc
  have hr := mergedInverseResidue_restrict_lcm Q₁ Q₂ c₁ c₂ m n
    b.leftModulus b.rightModulus b.leftCoefficient b.rightCoefficient hc hD₁ hD₂ hm hn hk₁ hk₂
  have hb : ZMod.stdAddChar (((h * b.period.gcdB (U * V) : ℤ) : ZMod b.period) *
      (mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m) (longInverseResidue Q₂ c₂ n) hc : ZMod b.period)) =
      b.phase m n (h * b.period.gcdB (U * V)) := by
    unfold PrimitiveBaseGates.phase pairedCRTPhase
    rw [ite_eq_left ⟨hm.of_dvd_right hD₁, hn.of_dvd_right hD₂⟩, dite_eq_left hcomp]
    exact congrArg (fun x : ZMod b.period ↦
      ZMod.stdAddChar (((h * b.period.gcdB (U * V) : ℤ) : ZMod b.period) * x))
      ((ZMod.natCast_eq_natCast_iff _ _ b.period).mpr hr)
  have he := pairedCRTPhase_eq_three_reciprocals Q₁ Q₂ c₁ c₂ m n b.period U V
    hperiod hB hUV hU hV hm hn hc h
  rw [hb] at he
  exact he

theorem pairedCRTPhase_eq_base_reciprocals
    (Q₁ Q₂ c₁ c₂ U V m n : ℕ) [NeZero Q₁] [NeZero Q₂] [NeZero U] [NeZero V]
    (b : PrimitiveBaseGates)
    (hQ₁ : Q₁ = b.leftModulus * U) (hQ₂ : Q₂ = b.rightModulus * V)
    (hperiod : Nat.lcm Q₁ Q₂ = b.period * (U * V))
    (hg : Nat.gcd Q₁ Q₂ = Nat.gcd b.leftModulus b.rightModulus)
    (hB : b.period.Coprime (U * V)) (hUV : U.Coprime V)
    (hk₁ : c₁ ≡ b.leftCoefficient [MOD b.leftModulus])
    (hk₂ : c₂ ≡ b.rightCoefficient [MOD b.rightModulus]) (h : ℤ) :
    pairedCRTPhase Q₁ Q₂ c₁ c₂ m n h =
      b.phase m n (h * b.period.gcdB (U * V)) *
        Kloosterman.reciprocalPhase U (h * b.period.gcdA (U * V) * U.gcdB V * c₁) (m : ZMod U) *
        Kloosterman.reciprocalPhase V (h * b.period.gcdA (U * V) * U.gcdA V * c₂) (n : ZMod V) := by
  by_cases hs : (m.Coprime Q₁ ∧ n.Coprime Q₂) ∧
      longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂]
  · exact pairedCRTPhase_eq_base_reciprocals_of_support Q₁ Q₂ c₁ c₂ U V m n b
      hQ₁ hQ₂ hperiod hg hB hUV hk₁ hk₂ hs.1.1 hs.1.2 hs.2 h
  · rw [pairedCRTPhase_zero_of_not_support Q₁ Q₂ c₁ c₂ m n hs h]
    by_cases hb : b.gate m n
    · by_cases hmU : m.Coprime U
      · have hnV : ¬ n.Coprime V := fun hnV ↦ hs
          ((inverseSupport_iff_baseGate Q₁ Q₂ c₁ c₂ U V m n b hQ₁ hQ₂ hg hk₁ hk₂).mpr ⟨hb, hmU, hnV⟩)
        have hnu : ¬ IsUnit (n : ZMod V) := fun hu ↦ hnV ((ZMod.isUnit_iff_coprime n V).mp hu)
        simp only [Kloosterman.reciprocalPhase, ite_eq_right hnu, mul_zero]
      · have hmu : ¬ IsUnit (m : ZMod U) := fun hu ↦ hmU ((ZMod.isUnit_iff_coprime m U).mp hu)
        simp only [Kloosterman.reciprocalPhase, ite_eq_right hmu, mul_zero, zero_mul]
    · rw [b.phase_zero_of_not_gate m n hb, zero_mul, zero_mul]

end

end Erdos287.PairPrimeMoment
