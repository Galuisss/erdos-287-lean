import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntegerRootClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Dilation

namespace Erdos287.PairPrimeMoment

noncomputable section

def sharedAuxZeroLift (q d : ℕ) [NeZero q] (b : ℤ) : ℤ :=
  (d : ℤ) * (((d : ZMod q)⁻¹ * (b : ZMod q)).val : ℤ)

theorem sharedAuxZeroLift_left (q d : ℕ) [NeZero q] (hqd : q.Coprime d) (b : ℤ) :
    (sharedAuxZeroLift q d b : ZMod q) = (b : ZMod q) := by
  have hu : IsUnit (d : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hqd.symm
  simp only [sharedAuxZeroLift, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

theorem sharedAuxZeroLift_right (q d : ℕ) [NeZero q] (b : ℤ) :
    (sharedAuxZeroLift q d b : ZMod d) = 0 := by
  simp only [sharedAuxZeroLift, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

theorem sharedIntegerClasses_mul (q d : ℕ) (hqd : q.Coprime d) (C B : ℤ)
    (hq : (C : ZMod q) = (B : ZMod q)) (hd : (C : ZMod d) = (B : ZMod d)) :
    (C : ZMod (q * d)) = (B : ZMod (q * d)) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  have hh := Int.coe_lcm_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hq)
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hd)
  simpa only [Int.lcm_natCast_natCast, hqd.lcm_eq_mul] using hh

theorem sharedAuxZeroLift_root (q d : ℕ) [NeZero q] (hqd : q.Coprime d)
    (C b : ℤ) (m : ℕ)
    (hC : (C : ZMod q) * ((d * m : ℕ) : ZMod q) = (b : ZMod q)) :
    (((d : ℤ) * C : ℤ) : ZMod (q * d)) * (m : ZMod (q * d)) =
      (sharedAuxZeroLift q d b : ZMod (q * d)) := by
  have hleft : (((d : ℤ) * C * m : ℤ) : ZMod q) = (sharedAuxZeroLift q d b : ZMod q) := by
    rw [sharedAuxZeroLift_left q d hqd b]
    push_cast at hC ⊢
    calc
      (d : ZMod q) * (C : ZMod q) * (m : ZMod q) = (C : ZMod q) * ((d : ZMod q) * m) := by ring
      _ = _ := hC
  have hright : (((d : ℤ) * C * m : ℤ) : ZMod d) = (sharedAuxZeroLift q d b : ZMod d) := by
    rw [sharedAuxZeroLift_right]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  simpa only [Int.cast_mul, Int.cast_natCast] using
    sharedIntegerClasses_mul q d hqd ((d : ℤ) * C * m) (sharedAuxZeroLift q d b) hleft hright

theorem sharedIntegerChar_dilate (d q : ℕ) [NeZero d] [NeZero q] (h C : ℤ) :
    ZMod.stdAddChar (((h * ((d : ℤ) * C) : ℤ) : ZMod (d * q))) =
      ZMod.stdAddChar (((h * C : ℤ) : ZMod q)) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp <;> ring

end

end Erdos287.PairPrimeMoment
