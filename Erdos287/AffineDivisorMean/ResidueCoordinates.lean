import Erdos287.AffineDivisorMean.BoxScale

/-! Actual residue coordinates for the two dispersion columns. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

noncomputable def residueCoordinate (u s : ℕ) (a : ℤ) : ℕ :=
  ((u : ZMod s)⁻¹ * (a : ZMod s)).val

theorem residueCoordinate_lt (u s : ℕ) [NeZero s] (a : ℤ) : residueCoordinate u s a < s := ZMod.val_lt _

theorem residueCoordinate_mul (u s : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s) :
    (u : ZMod s) * residueCoordinate u s a = (a : ZMod s) := by
  unfold residueCoordinate
  rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime u s).mpr hu), one_mul]

theorem residueCoordinate_compatible (u s : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s) :
    (s : ℤ) ∣ (u : ℤ) * residueCoordinate u s a - a := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ s).mp
  push_cast
  rw [residueCoordinate_mul u s a hu, sub_self]

theorem residue_of_product_congruence (u s n : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s)
    (hn : ((u * n : ℕ) : ZMod s) = (a : ZMod s)) : n % s = residueCoordinate u s a := by
  have hunit : IsUnit (u : ZMod s) := (ZMod.isUnit_iff_coprime u s).mpr hu
  have hh := congrArg (fun z : ZMod s => (u : ZMod s)⁻¹ * z) hn
  rw [Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] at hh
  have hv := congrArg ZMod.val hh
  simpa only [ZMod.val_natCast, residueCoordinate] using hv

theorem coprime_of_product_congruence (u s n : ℕ) [NeZero s] (a : ℤ)
    (ha : IsUnit (a : ZMod s)) (hn : ((u * n : ℕ) : ZMod s) = (a : ZMod s)) : u.Coprime s := by
  have hunit : IsUnit ((u : ZMod s) * (n : ZMod s)) := by rw [← Nat.cast_mul, hn]; exact ha
  exact (ZMod.isUnit_iff_coprime u s).mp (IsUnit.mul_iff.mp hunit).1

theorem residue_reconstruction (s ρ n : ℕ) (hn : n % s = ρ) : ρ + s * (n / s) = n := by
  simpa only [hn] using Nat.mod_add_div n s

theorem quotient_affine_identity (u s ρ n : ℕ) (a : ℤ) (hs : 0 < s)
    (hρ : n % s = ρ) (hcompat : (s : ℤ) ∣ (u : ℤ) * ρ - a) :
    ((u : ℤ) * n - a) / s = (u : ℤ) * (n / s : ℕ) + ((u : ℤ) * ρ - a) / s := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  have hn := residue_reconstruction s ρ n hρ
  have hn' : (n : ℤ) = ρ + (s : ℤ) * (n / s : ℕ) := by exact_mod_cast hn.symm
  have hc := Int.mul_ediv_cancel' hcompat
  have heq : (u : ℤ) * n - a = (s : ℤ) *
      ((u : ℤ) * (n / s : ℕ) + ((u : ℤ) * ρ - a) / s) := by
    rw [hn']
    nlinarith only [hc]
  rw [heq, Int.mul_ediv_cancel_left _ hs0]

theorem sum_residue_coordinates {R : Type*} [AddCommMonoid R] (P : Finset ℕ)
    (s ρ : ℕ) (hρ : ∀ n ∈ P, n % s = ρ) (f : ℕ → R) :
    (∑ n ∈ P, f n) = ∑ t ∈ P.image (fun n => n / s), f (ρ + s * t) := by
  classical
  have hinj : Set.InjOn (fun n => n / s) P := by
    intro n hn m hm hh
    have hn' := residue_reconstruction s ρ n (hρ n hn)
    have hm' := residue_reconstruction s ρ m (hρ m hm)
    dsimp only at hh
    rw [hh] at hn'
    exact hn'.symm.trans hm'
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro n hn
  rw [residue_reconstruction s ρ n (hρ n hn)]

theorem residue_quotients_in_interval (N Y s ρ : ℕ) (hs : 0 < s) (hNs : s ≤ N + 1) :
    ((Finset.Ioc N (N + Y)).filter (fun n => n % s = ρ)).image (fun n => n / s) ⊆
      Finset.Ioc 0 ((N + Y) / s) := by
  intro t ht
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (by omega) hs, Nat.div_le_div_right hn'.2⟩

end Erdos287.AffineDivisorMean
