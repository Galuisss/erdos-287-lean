import Erdos287.AffineDivisorMean.MomentOnSet

/-! Positive affine images of natural progressions, including signed intercepts. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

def affineNat (A : ℕ) (B : ℤ) (n : ℕ) : ℕ := ((A : ℤ) * n + B).toNat

theorem affineNat_in_interval (A N Y n : ℕ) (B : ℤ) (hA : 0 < A)
    (hn : n ∈ Finset.Ioc N (N + Y)) (hz : 0 < (A : ℤ) * n + B) :
    affineNat A B n ∈ Finset.Ioc (affineNat A B N) (affineNat A B N + A * Y) := by
  have hn' := Finset.mem_Ioc.mp hn
  have hAi : (0 : ℤ) < A := by exact_mod_cast hA
  have hlo : (A : ℤ) * N + B < (A : ℤ) * n + B := by
    have hh := mul_lt_mul_of_pos_left (by exact_mod_cast hn'.1 : (N : ℤ) < n) hAi
    omega
  have hup : (A : ℤ) * n + B ≤ (A : ℤ) * N + B + (A : ℤ) * Y := by
    have hh := mul_le_mul_of_nonneg_left (by exact_mod_cast hn'.2 : (n : ℤ) ≤ N + Y) hAi.le
    nlinarith only [hh]
  have hzn := Int.toNat_of_nonneg hz.le
  by_cases hbase : 0 ≤ (A : ℤ) * N + B
  · have hb := Int.toNat_of_nonneg hbase
    apply Finset.mem_Ioc.mpr
    dsimp [affineNat]
    constructor <;> omega
  · have hb : ((A : ℤ) * N + B).toNat = 0 := Int.toNat_of_nonpos (by omega)
    apply Finset.mem_Ioc.mpr
    dsimp [affineNat]
    rw [hb]
    constructor <;> omega

theorem affineNat_injective_on (A : ℕ) (B : ℤ) (hA : 0 < A) (S : Finset ℕ)
    (hpositive : ∀ n ∈ S, 0 < (A : ℤ) * n + B) : Set.InjOn (affineNat A B) S := by
  intro n hn m hm heq
  have hncast := Int.toNat_of_nonneg (hpositive n hn).le
  have hmcast := Int.toNat_of_nonneg (hpositive m hm).le
  have hz : (A : ℤ) * n + B = (A : ℤ) * m + B := by
    rw [← hncast, ← hmcast]
    exact_mod_cast heq
  have hmul : (A : ℤ) * n = (A : ℤ) * m := add_right_cancel hz
  have hnm : (n : ℤ) = m := mul_left_cancel₀ (by exact_mod_cast hA.ne') hmul
  exact_mod_cast hnm

theorem affineNat_modEq (A q n : ℕ) [NeZero q] (B : ℤ) (a : ZMod q)
    (hn : (n : ZMod q) = a) (hz : 0 ≤ (A : ℤ) * n + B) :
    (affineNat A B n : ZMod (A * q)) = (((A : ℤ) * a.val + B : ℤ) : ZMod (A * q)) := by
  have hnat : n ≡ a.val [MOD q] := (ZMod.natCast_eq_natCast_iff n a.val q).mp
    (hn.trans (ZMod.natCast_zmod_val a).symm)
  have hh : ((A * n : ℕ) : ZMod (A * q)) = ((A * a.val : ℕ) : ZMod (A * q)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hnat.mul_left' A)
  have hzcast : (affineNat A B n : ZMod (A * q)) = (((A : ℤ) * n + B : ℤ) : ZMod (A * q)) := by
    unfold affineNat
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
  rw [hzcast]
  push_cast
  simpa only [Nat.cast_mul] using congrArg (fun z : ZMod (A * q) => z + B) hh

/-- The divisor moment of an actual positive affine image retains the density `Y/q`. -/
theorem affine_moment_on_set (S : Finset ℕ) (N Y q A m h : ℕ) [NeZero q]
    (B : ℤ) (a : ZMod q) (hA : 0 < A)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y)) (hclass : ∀ n ∈ S, (n : ZMod q) = a)
    (hpositive : ∀ n ∈ S, 0 < (A : ℤ) * n + B)
    (hupper : ∀ n ∈ S, (((A : ℤ) * n + B : ℤ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ S, ((affineNat A B n).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        ((A * q).divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)) := by
  let : NeZero (A * q) := ⟨Nat.mul_ne_zero hA.ne' (NeZero.ne q)⟩
  have hAi : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hqi : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hdensity' : X ^ α ≤ ((A * Y : ℕ) : ℝ) / (A * q : ℕ) := by
    have heq : ((A * Y : ℕ) : ℝ) / (A * q : ℕ) = (Y : ℝ) / q := by push_cast; field_simp
    rw [heq]
    exact hdensity
  have himage : S.image (affineNat A B) ⊆ Finset.Ioc (affineNat A B N) (affineNat A B N + A * Y) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact affineNat_in_interval A N Y n B hA (hinterval hn) (hpositive n hn)
  have hclass' : ∀ z ∈ S.image (affineNat A B),
      (z : ZMod (A * q)) = (((A : ℤ) * a.val + B : ℤ) : ZMod (A * q)) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact affineNat_modEq A q n B a (hclass n hn) (hpositive n hn).le
  have hupper' : ∀ z ∈ S.image (affineNat A B), (z : ℝ) ≤ X := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    have hh := hupper n hn
    have heq : ((affineNat A B n : ℕ) : ℤ) = (A : ℤ) * n + B := Int.toNat_of_nonneg (hpositive n hn).le
    exact (by exact_mod_cast heq : (affineNat A B n : ℝ) = (((A : ℤ) * n + B : ℤ) : ℝ)).le.trans hh
  have hh := progression_moment_on_set (S.image (affineNat A B)) (affineNat A B N) (A * Y) (A * q) m h
    ((((A : ℤ) * a.val + B : ℤ) : ZMod (A * q))) hX hα hα' hm himage hclass' hupper' hdensity'
  rw [Finset.sum_image (affineNat_injective_on A B hA S hpositive)] at hh
  have hscale : ((A * Y : ℕ) : ℝ) / (A * q : ℕ) = (Y : ℝ) / q := by push_cast; field_simp
  simpa only [hscale] using hh

end Erdos287.AffineDivisorMean
