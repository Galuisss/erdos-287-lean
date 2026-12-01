import Erdos287.Kloosterman.CRT
import Mathlib.Tactic.LinearCombination

namespace Erdos287.PairPrimeMoment

noncomputable section

def normalizedMainFrequency (B a j q : ℕ) (h : ℤ) : ZMod q :=
  ((h * ((j : ℤ) - a) : ℤ) : ZMod q) * (((B * j : ℕ) : ZMod q))⁻¹

theorem zmod_bezoutA_inverse (B q : ℕ) (hB : B.Coprime q) :
    (B.gcdA q : ZMod q) = (B : ZMod q)⁻¹ := by
  have hbez : (B : ℤ) * B.gcdA q + (q : ℤ) * B.gcdB q = 1 := by
    have he := Nat.gcd_eq_gcd_ab B q
    rw [hB.gcd_eq_one] at he
    exact_mod_cast he.symm
  have hz := congrArg (fun x : ℤ ↦ (x : ZMod q)) hbez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, Int.cast_one] at hz
  have hu := (ZMod.isUnit_iff_coprime B q).mpr hB
  calc
    _ = (B : ZMod q)⁻¹ * ((B : ZMod q) * (B.gcdA q : ZMod q)) := by
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
    _ = _ := by rw [hz, mul_one]

theorem zmod_product_inv_of_units (q : ℕ) (x y : ZMod q) (hx : IsUnit x) (hy : IsUnit y) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← Units.val_mul, ZMod.inv_coe_unit]
  simp only [mul_inv_rev, Units.val_mul, ZMod.inv_coe_unit]
  exact mul_comm _ _

theorem normalizedMainFrequency_eq (B a j q : ℕ) (hB : B.Coprime q) (hj : j.Coprime q) (h : ℤ) :
    normalizedMainFrequency B a j q h =
      (h : ZMod q) * (B.gcdA q : ZMod q) * (1 - (a : ZMod q) * (j : ZMod q)⁻¹) := by
  have huB := (ZMod.isUnit_iff_coprime B q).mpr hB
  have huj := (ZMod.isUnit_iff_coprime j q).mpr hj
  unfold normalizedMainFrequency
  rw [Nat.cast_mul, zmod_product_inv_of_units q _ _ huB huj, ← zmod_bezoutA_inverse B q hB]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  have hcancel := ZMod.mul_inv_of_unit (j : ZMod q) huj
  linear_combination (h : ZMod q) * (B.gcdA q : ZMod q) * hcancel

theorem normalizedMainFrequency_cast (B a j q d : ℕ)
    (hd : d ∣ q) (hB : B.Coprime q) (hj : j.Coprime q) (h : ℤ) :
    ZMod.castHom hd (ZMod d) (normalizedMainFrequency B a j q h) =
      (h : ZMod d) * (B.gcdA q : ZMod d) * (1 - (a : ZMod d) * (j : ZMod d)⁻¹) := by
  have hi : ZMod.castHom hd (ZMod d) (j : ZMod q)⁻¹ = (j : ZMod d)⁻¹ := by
    rw [Kloosterman.zmod_map_inv_of_isUnit _ ((ZMod.isUnit_iff_coprime j q).mpr hj), map_natCast]
  rw [normalizedMainFrequency_eq B a j q hB hj h]
  simp only [map_mul, map_sub, map_one, map_intCast, map_natCast, hi]

theorem normalizedMainFrequency_val_cast (B a j q d : ℕ) [NeZero q]
    (hd : d ∣ q) (hB : B.Coprime q) (hj : j.Coprime q) (h : ℤ) :
    ((normalizedMainFrequency B a j q h).val : ZMod d) =
      (h : ZMod d) * (B.gcdA q : ZMod d) * (1 - (a : ZMod d) * (j : ZMod d)⁻¹) := by
  have he := congrArg (ZMod.castHom hd (ZMod d))
    (ZMod.natCast_zmod_val (normalizedMainFrequency B a j q h))
  simp only [map_natCast] at he
  exact he.trans (normalizedMainFrequency_cast B a j q d hd hB hj h)

end

end Erdos287.PairPrimeMoment
