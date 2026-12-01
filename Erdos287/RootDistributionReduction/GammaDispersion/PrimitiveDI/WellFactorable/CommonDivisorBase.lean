import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.BaseGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalBase

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem longInverseResidue_dilate_cancel (B c d m : ℕ) [NeZero B]
    (hd : d.Coprime B) (hm : m.Coprime B) :
    (d : ZMod B) * (longInverseResidue B c (d * m) : ZMod B) = (longInverseResidue B c m : ZMod B) := by
  have hu : IsUnit (((d * m : ℕ) : ZMod B)) := (ZMod.isUnit_iff_coprime _ _).mpr (hd.mul_left hm)
  have hm' : IsUnit (m : ZMod B) := (ZMod.isUnit_iff_coprime _ _).mpr hm
  have hi : (d : ZMod B) * (((d * m : ℕ) : ZMod B))⁻¹ = (m : ZMod B)⁻¹ := by
    calc
      _ = ((d : ZMod B) * (((d * m : ℕ) : ZMod B))⁻¹) * ((m : ZMod B) * (m : ZMod B)⁻¹) := by
        rw [ZMod.mul_inv_of_unit _ hm', mul_one]
      _ = (((d * m : ℕ) : ZMod B) * (((d * m : ℕ) : ZMod B))⁻¹) * (m : ZMod B)⁻¹ := by
        rw [Nat.cast_mul]
        ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, one_mul]
  simp only [longInverseResidue, ZMod.natCast_zmod_val]
  calc
    _ = (c : ZMod B) * ((d : ZMod B) * (((d * m : ℕ) : ZMod B))⁻¹) := by ring
    _ = _ := by rw [hi]

theorem sharedCommon_equal_modulus_gate (B c₁ c₂ d m n : ℕ) [NeZero B] (hd : d.Coprime B) :
    ((d * m).Coprime B ∧ (d * n).Coprime B ∧
      longInverseResidue B c₁ (d * m) ≡ longInverseResidue B c₂ (d * n) [MOD B]) ↔
    (m.Coprime B ∧ n.Coprime B ∧ longInverseResidue B c₁ m ≡ longInverseResidue B c₂ n [MOD B]) := by
  have hdm : (d * m).Coprime B ↔ m.Coprime B :=
    ⟨fun h ↦ (Nat.coprime_mul_iff_left.mp h).2, fun h ↦ hd.mul_left h⟩
  have hdn : (d * n).Coprime B ↔ n.Coprime B :=
    ⟨fun h ↦ (Nat.coprime_mul_iff_left.mp h).2, fun h ↦ hd.mul_left h⟩
  rw [hdm, hdn]
  apply and_congr_right
  intro hm
  apply and_congr_right
  intro hn
  constructor
  · intro h
    apply (ZMod.natCast_eq_natCast_iff _ _ B).mp
    have he := (ZMod.natCast_eq_natCast_iff _ _ B).mpr h
    calc
      _ = (d : ZMod B) * (longInverseResidue B c₁ (d * m) : ZMod B) :=
        (longInverseResidue_dilate_cancel B c₁ d m hd hm).symm
      _ = (d : ZMod B) * (longInverseResidue B c₂ (d * n) : ZMod B) := congrArg (fun x : ZMod B ↦ (d : ZMod B) * x) he
      _ = _ := longInverseResidue_dilate_cancel B c₂ d n hd hn
  · intro h
    apply (ZMod.natCast_eq_natCast_iff _ _ B).mp
    apply ((ZMod.isUnit_iff_coprime _ _).mpr hd).mul_left_cancel
    calc
      _ = (longInverseResidue B c₁ m : ZMod B) := longInverseResidue_dilate_cancel B c₁ d m hd hm
      _ = (longInverseResidue B c₂ n : ZMod B) := (ZMod.natCast_eq_natCast_iff _ _ B).mpr h
      _ = _ := (longInverseResidue_dilate_cancel B c₂ d n hd hn).symm

theorem reciprocalBaseCoordinate_dilate_cancel (B A c d m : ℕ) [NeZero B]
    (hd : d.Coprime B) (hm : m.Coprime B) :
    (d : ZMod B) * reciprocalBaseCoordinate B A c (d * m) = reciprocalBaseCoordinate B A c m := by
  simpa only [longInverseResidue, ZMod.natCast_zmod_val, reciprocalBaseCoordinate] using
    longInverseResidue_dilate_cancel B (A * c) d m hd hm

end

end Erdos287.PairPrimeMoment
