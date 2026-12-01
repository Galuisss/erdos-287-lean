import Erdos287.TypeIIDeletions.CrossClassCount

namespace Erdos287.TypeIIDeletions

open scoped Classical
open Erdos287.AffineDivisorMean

theorem cross_affine_u_modEq (s p n₁ n₂ u v A : ℕ) [NeZero s] (a B : ℤ)
    (hp : p.Prime) (ha : IsUnit (a : ZMod s)) (hpn : p ∣ n₁)
    (hA : ¬p ∣ A) (hB : ¬(p : ℤ) ∣ B)
    (hu : ((u * n₁ : ℕ) : ZMod s) = (a : ZMod s))
    (hv : ((v * n₁ : ℕ) : ZMod s) = (a : ZMod s))
    (huP : p ∣ ((A : ℤ) * u * n₂ + B).natAbs)
    (hvP : p ∣ ((A : ℤ) * v * n₂ + B).natAbs) :
    u ≡ v [MOD s * p] := by
  have hn := coprime_of_product_congruence n₁ s u a ha (by simpa only [Nat.mul_comm] using hu)
  have hps : s.Coprime p := (hn.of_dvd_left hpn).symm
  have hnunit := (ZMod.isUnit_iff_coprime n₁ s).mpr hn
  have hsmod : u ≡ v [MOD s] := by
    apply (ZMod.natCast_eq_natCast_iff u v s).mp
    apply hnunit.mul_right_cancel
    simpa only [Nat.cast_mul] using hu.trans hv.symm
  have hpolyU : (A : ZMod p) * u * n₂ + (B : ZMod p) = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr huP)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh
  have hpolyV : (A : ZMod p) * v * n₂ + (B : ZMod p) = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hvP)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh
  have hB0 : (B : ZMod p) ≠ 0 := by
    intro hzero
    exact hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hzero)
  have hn₂0 : (n₂ : ZMod p) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero, zero_add] at hpolyU
    exact hB0 hpolyU
  have hn₂p : ¬p ∣ n₂ := by
    intro hd
    exact hn₂0 ((ZMod.natCast_eq_zero_iff n₂ p).mpr hd)
  have hAunit := (ZMod.isUnit_iff_coprime A p).mpr (hp.coprime_iff_not_dvd.mpr hA).symm
  have hn₂unit := (ZMod.isUnit_iff_coprime n₂ p).mpr (hp.coprime_iff_not_dvd.mpr hn₂p).symm
  have hpprod : (A : ZMod p) * u * n₂ = (A : ZMod p) * v * n₂ :=
    add_right_cancel (hpolyU.trans hpolyV.symm)
  have hpmod : u ≡ v [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff u v p).mp
    rw [mul_assoc, mul_assoc] at hpprod
    exact hn₂unit.mul_right_cancel (hAunit.mul_left_cancel hpprod)
  simpa only [hps.lcm_eq_mul] using Nat.mod_lcm hsmod hpmod

end Erdos287.TypeIIDeletions
