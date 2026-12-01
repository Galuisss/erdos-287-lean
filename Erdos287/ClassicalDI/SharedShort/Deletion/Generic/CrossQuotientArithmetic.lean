import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelProduct
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Counting

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem unit_intCast_mul_modulus (a : ℤ) (s p : ℕ) (hp : p.Prime)
    (hs : IsUnit (a : ZMod s)) (ha : ¬(p : ℤ) ∣ a) : IsUnit (a : ZMod (s * p)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] at hs ⊢
  have hpa : ¬p ∣ a.natAbs := by simpa only [← Int.natCast_dvd] using ha
  exact (hs.symm.mul_right (hp.coprime_iff_not_dvd.mpr hpa).symm).symm

theorem quotient_divisor_congruence (u n s p : ℕ) (a : ℤ)
    (hn : ((u * n : ℕ) : ZMod s) = (a : ZMod s))
    (hp : p ∣ (((u : ℤ) * n - a) / s).natAbs) :
    ((u * n : ℕ) : ZMod (s * p)) = (a : ZMod (s * p)) := by
  have hs : (s : ℤ) ∣ (u : ℤ) * n - a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ s).mp
    push_cast
    rw [← Nat.cast_mul, hn, sub_self]
  have hp' : (p : ℤ) ∣ ((u : ℤ) * n - a) / s := Int.natCast_dvd.mpr hp
  have hprod : ((s * p : ℕ) : ℤ) ∣ (u : ℤ) * n - a := by
    obtain ⟨k, hk⟩ := hp'
    refine ⟨k, ?_⟩
    have he := Int.mul_ediv_cancel' hs
    rw [hk] at he
    push_cast
    nlinarith only [he]
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (s * p)).mpr hprod
  push_cast at hh
  simpa only [Nat.cast_mul, sub_eq_zero] using hh

theorem two_progressions_residue (u n₁ n₂ s : ℕ) [NeZero s] (a : ℤ)
    (ha : IsUnit (a : ZMod s))
    (h₁ : ((u * n₁ : ℕ) : ZMod s) = (a : ZMod s))
    (h₂ : ((u * n₂ : ℕ) : ZMod s) = (a : ZMod s)) :
    (n₂ : ZMod s) = (n₁ : ZMod s) := by
  have hu := coprime_of_product_congruence u s n₁ a ha h₁
  have hunit := (ZMod.isUnit_iff_coprime u s).mpr hu
  have hh := congrArg (fun z : ZMod s => (u : ZMod s)⁻¹ * z) (h₂.trans h₁.symm)
  simpa only [Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] using hh

theorem Region.S_le_V {ι : Type*} (R : Region ι) : R.S ≤ R.V := by
  have hh := b5_density_gap (Threshold.legacy_quarter_le R.common_start)
  have hp := Real.rpow_nonneg (pos_of_M26_quarter_le R.common_start).le (3 * b5Alpha)
  have hlarge : 1024 ≤ R.x ^ b5Tau := by linarith only [hh, hp]
  have hd := (le_div_iff₀ R.S_pos).mp R.scale_separation
  have ht := mul_le_mul_of_nonneg_right hlarge R.S_pos.le
  linarith only [hd, ht, R.S_pos]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
