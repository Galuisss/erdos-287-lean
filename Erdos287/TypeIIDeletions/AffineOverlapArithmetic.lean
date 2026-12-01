import Erdos287.TypeIIDeletions.MergedRootCount

namespace Erdos287.TypeIIDeletions

open scoped Classical

theorem affine_product_zero_mod {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (t e : ℕ) (he : e ∣ ∏ j ∈ J, ((A j : ℤ) * t + B j).natAbs) :
    (∏ j ∈ J, ((A j : ZMod e) * t + (B j : ZMod e))) = 0 := by
  have habs : (∏ j ∈ J, ((A j : ℤ) * t + B j)).natAbs =
      ∏ j ∈ J, ((A j : ℤ) * t + B j).natAbs := map_prod Int.natAbsHom _ _
  have hd : (e : ℤ) ∣ ∏ j ∈ J, ((A j : ℤ) * t + B j) := Int.natCast_dvd.mpr (habs.symm ▸ he)
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mpr hd
  simpa only [Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh

theorem affine_product_coprime {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (t e : ℕ) (he : e ∣ ∏ j ∈ J, ((A j : ℤ) * t + B j).natAbs)
    (hB : ∀ j ∈ J, (B j).natAbs.Coprime e) : t.Coprime e := by
  apply Nat.coprime_of_dvd
  intro p hp hpt hpe
  obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpe.trans he)
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpj)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff t p).mpr hpt, mul_zero, zero_add] at hh
  have hBj : p ∣ (B j).natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hh)
  exact (hp.coprime_iff_not_dvd.mp ((hB j hj).of_dvd_right hpe).symm) hBj

theorem affine_overlap_coprime_modulus {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (t s e : ℕ) (a : ℤ) (ht : (t : ZMod s) = (a : ZMod s))
    (he : e ∣ ∏ j ∈ J, ((A j : ℤ) * t + B j).natAbs)
    (hA : ∀ j ∈ J, (((A j : ℤ) * a + B j).natAbs).Coprime e) : s.Coprime e := by
  apply Nat.coprime_of_dvd
  intro p hp hps hpe
  obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpe.trans he)
  have ht' : (t : ZMod p) = (a : ZMod p) := by
    have hh := congrArg (ZMod.castHom hps (ZMod p)) ht
    simpa only [map_natCast, map_intCast] using hh
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpj)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ht'] at hh
  have hd : p ∣ ((A j : ℤ) * a + B j).natAbs := by
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh
  exact (hp.coprime_iff_not_dvd.mp ((hA j hj).of_dvd_right hpe).symm) hd

end Erdos287.TypeIIDeletions
