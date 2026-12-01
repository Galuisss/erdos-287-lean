import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Normalizer

namespace Erdos287.PairPrimeMoment

noncomputable section

def reciprocalBaseCoordinate (D A c m : ℕ) : ZMod D :=
  (((A * c : ℕ) : ZMod D)) * (m : ZMod D)⁻¹

theorem reciprocalBaseCoordinate_of_modEq (D R A c m : ℕ)
    (hc : R * m ≡ A * c [MOD D]) (hu : IsUnit (m : ZMod D)) :
    (R : ZMod D) = reciprocalBaseCoordinate D A c m := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ D).mpr hc
  simp only [Nat.cast_mul] at he
  calc
    _ = (R : ZMod D) * ((m : ZMod D) * (m : ZMod D)⁻¹) := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]
    _ = ((R : ZMod D) * (m : ZMod D)) * (m : ZMod D)⁻¹ := by ring
    _ = _ := by rw [he]; simp only [reciprocalBaseCoordinate, Nat.cast_mul]

end

end Erdos287.PairPrimeMoment
