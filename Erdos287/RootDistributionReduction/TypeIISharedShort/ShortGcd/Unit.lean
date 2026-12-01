import Erdos287.TypeIIDeletions.ShortQuotientCount

namespace Erdos287.PairPrimeMoment

open Erdos287.TypeIIDeletions

theorem typeIIShared_unit_intCast_mul_of_divisor (a : ℤ) (s d : ℕ)
    (hs : IsUnit (a : ZMod s)) (hds : d ∣ s) : IsUnit (a : ZMod (s * d)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast] at hs ⊢
  exact hs.mul_left (hs.of_dvd_left hds)

end Erdos287.PairPrimeMoment
