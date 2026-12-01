import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase
import Erdos287.Kloosterman.CRT

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local instance] lcmNeZero

theorem stdAddChar_modulus_eq (q r : ℕ) [NeZero q] [NeZero r] (he : q = r)
    (h : ℤ) (a : ℕ) :
    ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) =
      ZMod.stdAddChar ((h : ZMod r) * (a : ZMod r)) := by
  subst r
  rfl

theorem stdAddChar_three_moduli (B U V : ℕ) [NeZero B] [NeZero U] [NeZero V]
    (hB : B.Coprime (U * V)) (hUV : U.Coprime V) (h : ℤ) (a : ℕ) :
    ZMod.stdAddChar ((h : ZMod (B * (U * V))) * (a : ZMod (B * (U * V)))) =
      ZMod.stdAddChar (((h * B.gcdB (U * V) : ℤ) : ZMod B) * (a : ZMod B)) *
        ZMod.stdAddChar (((h * B.gcdA (U * V) * U.gcdB V : ℤ) : ZMod U) * (a : ZMod U)) *
        ZMod.stdAddChar (((h * B.gcdA (U * V) * U.gcdA V : ℤ) : ZMod V) * (a : ZMod V)) := by
  rw [Kloosterman.stdAddChar_crt B (U * V) hB]
  have he : (B.gcdA (U * V) : ZMod (U * V)) *
      (ZMod.chineseRemainder hB ((h : ZMod (B * (U * V))) * (a : ZMod (B * (U * V))))).2 =
      ((h * B.gcdA (U * V) : ℤ) : ZMod (U * V)) * (a : ZMod (U * V)) := by
    simp only [map_mul, map_intCast, map_natCast, Prod.snd_mul, Prod.snd_intCast,
      Prod.snd_natCast, Int.cast_mul]
    ring
  have hf : (B.gcdB (U * V) : ZMod B) *
      (ZMod.chineseRemainder hB ((h : ZMod (B * (U * V))) * (a : ZMod (B * (U * V))))).1 =
      ((h * B.gcdB (U * V) : ℤ) : ZMod B) * (a : ZMod B) := by
    simp only [map_mul, map_intCast, map_natCast, Prod.fst_mul, Prod.fst_intCast,
      Prod.fst_natCast, Int.cast_mul]
    ring
  rw [he, hf, Kloosterman.stdAddChar_crt U V hUV]
  simp only [map_mul, map_intCast, map_natCast, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_intCast, Prod.snd_intCast, Prod.fst_natCast, Prod.snd_natCast, Int.cast_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem longInverseResidue_cast_of_dvd (Q c m d : ℕ) [NeZero Q]
    (hd : d ∣ Q) (hm : m.Coprime Q) :
    (longInverseResidue Q c m : ZMod d) = (c : ZMod d) * (m : ZMod d)⁻¹ := by
  have he : (longInverseResidue Q c m : ZMod Q) =
      (c : ZMod Q) * (m : ZMod Q)⁻¹ := by
    simp only [longInverseResidue, ZMod.natCast_zmod_val]
  have hh := congrArg (ZMod.castHom hd (ZMod d)) he
  rw [map_mul, Kloosterman.zmod_map_inv_of_isUnit _
    ((ZMod.isUnit_iff_coprime m Q).mpr hm)] at hh
  simpa only [map_natCast] using hh

theorem mergedInverseResidue_cast_left (Q₁ Q₂ c₁ c₂ m n d : ℕ) [NeZero Q₁] [NeZero Q₂]
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (hd : d ∣ Q₁) (hm : m.Coprime Q₁) :
    (mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m)
      (longInverseResidue Q₂ c₂ n) hc : ZMod d) = (c₁ : ZMod d) * (m : ZMod d)⁻¹ := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ d).mpr
    ((mergedRootResidue_spec Q₁ Q₂ _ _ hc).1.of_dvd hd)]
  exact longInverseResidue_cast_of_dvd Q₁ c₁ m d hd hm

theorem mergedInverseResidue_cast_right (Q₁ Q₂ c₁ c₂ m n d : ℕ) [NeZero Q₁] [NeZero Q₂]
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (hd : d ∣ Q₂) (hn : n.Coprime Q₂) :
    (mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m)
      (longInverseResidue Q₂ c₂ n) hc : ZMod d) = (c₂ : ZMod d) * (n : ZMod d)⁻¹ := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ d).mpr
    ((mergedRootResidue_spec Q₁ Q₂ _ _ hc).2.of_dvd hd)]
  exact longInverseResidue_cast_of_dvd Q₂ c₂ n d hd hn

theorem mergedInverseResidue_restrict_left (Q₁ Q₂ c₁ c₂ m n D k : ℕ)
    [NeZero Q₁] [NeZero Q₂] [NeZero D]
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (hD : D ∣ Q₁) (hm : m.Coprime Q₁) (hk : c₁ ≡ k [MOD D]) :
    mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m)
      (longInverseResidue Q₂ c₂ n) hc ≡ longInverseResidue D k m [MOD D] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [mergedInverseResidue_cast_left Q₁ Q₂ c₁ c₂ m n D hc hD hm,
    (ZMod.natCast_eq_natCast_iff _ _ D).mpr hk]
  simp only [longInverseResidue, ZMod.natCast_zmod_val]

theorem mergedInverseResidue_restrict_right (Q₁ Q₂ c₁ c₂ m n D k : ℕ)
    [NeZero Q₁] [NeZero Q₂] [NeZero D]
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (hD : D ∣ Q₂) (hn : n.Coprime Q₂) (hk : c₂ ≡ k [MOD D]) :
    mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m)
      (longInverseResidue Q₂ c₂ n) hc ≡ longInverseResidue D k n [MOD D] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [mergedInverseResidue_cast_right Q₁ Q₂ c₁ c₂ m n D hc hD hn,
    (ZMod.natCast_eq_natCast_iff _ _ D).mpr hk]
  simp only [longInverseResidue, ZMod.natCast_zmod_val]

theorem restrictedInverseCompatibility (Q₁ Q₂ c₁ c₂ m n D₁ D₂ k₁ k₂ : ℕ)
    [NeZero Q₁] [NeZero Q₂] [NeZero D₁] [NeZero D₂]
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (hD₁ : D₁ ∣ Q₁) (hD₂ : D₂ ∣ Q₂)
    (hm : m.Coprime Q₁) (hn : n.Coprime Q₂)
    (hk₁ : c₁ ≡ k₁ [MOD D₁]) (hk₂ : c₂ ≡ k₂ [MOD D₂]) :
    longInverseResidue D₁ k₁ m ≡ longInverseResidue D₂ k₂ n [MOD Nat.gcd D₁ D₂] :=
  ((mergedInverseResidue_restrict_left Q₁ Q₂ c₁ c₂ m n D₁ k₁ hc hD₁ hm hk₁).of_dvd
    (Nat.gcd_dvd_left D₁ D₂)).symm.trans
      ((mergedInverseResidue_restrict_right Q₁ Q₂ c₁ c₂ m n D₂ k₂ hc hD₂ hn hk₂).of_dvd
        (Nat.gcd_dvd_right D₁ D₂))

theorem mergedInverseResidue_restrict_lcm (Q₁ Q₂ c₁ c₂ m n D₁ D₂ k₁ k₂ : ℕ)
    [NeZero Q₁] [NeZero Q₂] [NeZero D₁] [NeZero D₂]
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (hD₁ : D₁ ∣ Q₁) (hD₂ : D₂ ∣ Q₂)
    (hm : m.Coprime Q₁) (hn : n.Coprime Q₂)
    (hk₁ : c₁ ≡ k₁ [MOD D₁]) (hk₂ : c₂ ≡ k₂ [MOD D₂]) :
    mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m)
      (longInverseResidue Q₂ c₂ n) hc ≡
        mergedRootResidue D₁ D₂ (longInverseResidue D₁ k₁ m) (longInverseResidue D₂ k₂ n)
          (restrictedInverseCompatibility Q₁ Q₂ c₁ c₂ m n D₁ D₂ k₁ k₂ hc hD₁ hD₂ hm hn hk₁ hk₂)
      [MOD Nat.lcm D₁ D₂] := by
  have hs := mergedRootResidue_spec D₁ D₂ (longInverseResidue D₁ k₁ m)
    (longInverseResidue D₂ k₂ n)
    (restrictedInverseCompatibility Q₁ Q₂ c₁ c₂ m n D₁ D₂ k₁ k₂ hc hD₁ hD₂ hm hn hk₁ hk₂)
  exact Nat.mod_lcm
    ((mergedInverseResidue_restrict_left Q₁ Q₂ c₁ c₂ m n D₁ k₁ hc hD₁ hm hk₁).trans hs.1.symm)
    ((mergedInverseResidue_restrict_right Q₁ Q₂ c₁ c₂ m n D₂ k₂ hc hD₂ hn hk₂).trans hs.2.symm)

theorem pairedCRTPhase_eq_three_reciprocals
    (Q₁ Q₂ c₁ c₂ m n B U V : ℕ) [NeZero Q₁] [NeZero Q₂]
    [NeZero B] [NeZero U] [NeZero V]
    (hperiod : Nat.lcm Q₁ Q₂ = B * (U * V))
    (hB : B.Coprime (U * V)) (hUV : U.Coprime V)
    (hU : U ∣ Q₁) (hV : V ∣ Q₂)
    (hm : m.Coprime Q₁) (hn : n.Coprime Q₂)
    (hc : longInverseResidue Q₁ c₁ m ≡ longInverseResidue Q₂ c₂ n [MOD Nat.gcd Q₁ Q₂])
    (h : ℤ) :
    pairedCRTPhase Q₁ Q₂ c₁ c₂ m n h =
      ZMod.stdAddChar (((h * B.gcdB (U * V) : ℤ) : ZMod B) *
        (mergedRootResidue Q₁ Q₂ (longInverseResidue Q₁ c₁ m)
          (longInverseResidue Q₂ c₂ n) hc : ZMod B)) *
      Kloosterman.reciprocalPhase U
        (h * B.gcdA (U * V) * U.gcdB V * c₁) (m : ZMod U) *
      Kloosterman.reciprocalPhase V
        (h * B.gcdA (U * V) * U.gcdA V * c₂) (n : ZMod V) := by
  rw [pairedCRTPhase, ite_eq_left ⟨hm, hn⟩, dite_eq_left hc]
  rw [stdAddChar_modulus_eq _ _ hperiod h _, stdAddChar_three_moduli B U V hB hUV]
  rw [mergedInverseResidue_cast_left Q₁ Q₂ c₁ c₂ m n U hc hU hm,
    mergedInverseResidue_cast_right Q₁ Q₂ c₁ c₂ m n V hc hV hn]
  simp only [Kloosterman.reciprocalPhase,
    (ZMod.isUnit_iff_coprime m U).mpr (hm.of_dvd_right hU),
    (ZMod.isUnit_iff_coprime n V).mpr (hn.of_dvd_right hV), ite_true, Int.cast_mul,
    Int.cast_natCast, mul_assoc]

end

end Erdos287.PairPrimeMoment
