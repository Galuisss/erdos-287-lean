import Erdos287.AffineDivisorMean.Natural

/-! Signed affine factors: split each individual moment and reflect its negative part. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

theorem affine_abs_moment_on_set (S : Finset ℕ) (N Y q A m h : ℕ) [NeZero q]
    (B : ℤ) (a : ZMod q) (hA : 0 < A)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y)) (hclass : ∀ n ∈ S, (n : ZMod q) = a)
    (hnonzero : ∀ n ∈ S, (A : ℤ) * n + B ≠ 0)
    (hupper : ∀ n ∈ S, (((A : ℤ) * n + B).natAbs : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ S, ((((A : ℤ) * n + B).natAbs).divisors.card : ℝ) ^ h) ≤
      2 * ((2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        ((A * q).divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h))) := by
  classical
  let P := S.filter (fun n : ℕ => 0 < (A : ℤ) * n + B)
  let Q := S.filter (fun n : ℕ => (A : ℤ) * n + B < 0)
  let C := N + Y + 1
  let rev : ℕ → ℕ := fun n => C - n
  let B' := -(A : ℤ) * C - B
  have hnC (n : ℕ) (hn : n ∈ S) : n ≤ C := by
    have hh := (Finset.mem_Ioc.mp (hinterval hn)).2
    dsimp [C]
    omega
  have hplus := affine_moment_on_set P N Y q A m h B a hA hX hα hα' hm
    ((Finset.filter_subset _ _).trans hinterval) (fun n hn => hclass n (Finset.mem_filter.mp hn).1)
    (fun _ hn => (Finset.mem_filter.mp hn).2)
    (fun n hn => by
      have hh := hupper n (Finset.mem_filter.mp hn).1
      have heq := Int.natAbs_of_nonneg (Finset.mem_filter.mp hn).2.le
      rw [← heq]
      simpa only [Int.cast_natCast] using hh) hdensity
  have hplus' : (∑ n ∈ P, ((((A : ℤ) * n + B).natAbs).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        ((A * q).divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)) := by
    convert hplus using 1
    apply Finset.sum_congr rfl
    intro n hn
    have heq : affineNat A B n = ((A : ℤ) * n + B).natAbs := by
      apply Int.ofNat_inj.mp
      rw [affineNat, Int.toNat_of_nonneg (Finset.mem_filter.mp hn).2.le,
        Int.natAbs_of_nonneg (Finset.mem_filter.mp hn).2.le]
    rw [heq]
  have hrevInterval : Q.image rev ⊆ Finset.Ioc 0 Y := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    have hh := Finset.mem_Ioc.mp (hinterval (Finset.mem_filter.mp hn).1)
    dsimp [rev, C]
    exact Finset.mem_Ioc.mpr (by omega)
  have hrevInj : Set.InjOn rev Q := by
    intro n hn z hz hh
    have hn' := hnC n (Finset.mem_filter.mp hn).1
    have hz' := hnC z (Finset.mem_filter.mp hz).1
    dsimp [rev] at hh
    omega
  have hvalue (n : ℕ) (hn : n ∈ Q) : (A : ℤ) * rev n + B' = -((A : ℤ) * n + B) := by
    have hn' := hnC n (Finset.mem_filter.mp hn).1
    dsimp [rev, B']
    rw [Int.ofNat_sub hn']
    ring
  have hrevClass : ∀ z ∈ Q.image rev, (z : ZMod q) = (C : ZMod q) - a := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    dsimp [rev]
    rw [Nat.cast_sub (hnC n (Finset.mem_filter.mp hn).1), hclass n (Finset.mem_filter.mp hn).1]
  have hnegative := affine_moment_on_set (Q.image rev) 0 Y q A m h B' ((C : ZMod q) - a)
    hA hX hα hα' hm (by simpa only [Nat.zero_add] using hrevInterval) hrevClass
    (fun z hz => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      rw [hvalue n hn]
      exact neg_pos.mpr (Finset.mem_filter.mp hn).2)
    (fun z hz => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      rw [hvalue n hn, ← Int.ofNat_natAbs_of_nonpos (Finset.mem_filter.mp hn).2.le]
      simpa only [Int.cast_natCast] using hupper n (Finset.mem_filter.mp hn).1) hdensity
  have hnegative' : (∑ n ∈ Q, ((((A : ℤ) * n + B).natAbs).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        ((A * q).divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)) := by
    rw [Finset.sum_image hrevInj] at hnegative
    convert hnegative using 1
    apply Finset.sum_congr rfl
    intro n hn
    have heq : affineNat A B' (rev n) = ((A : ℤ) * n + B).natAbs := by
      unfold affineNat
      rw [hvalue n hn]
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg (by linarith [(Finset.mem_filter.mp hn).2]),
        Int.ofNat_natAbs_of_nonpos (Finset.mem_filter.mp hn).2.le]
    rw [heq]
  have hsplit :
      (∑ n ∈ S, ((((A : ℤ) * n + B).natAbs).divisors.card : ℝ) ^ h) =
      (∑ n ∈ P, ((((A : ℤ) * n + B).natAbs).divisors.card : ℝ) ^ h) +
        (∑ n ∈ Q, ((((A : ℤ) * n + B).natAbs).divisors.card : ℝ) ^ h) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hh := hnonzero n hn
    by_cases hp : 0 < (A : ℤ) * n + B
    · simp [hp, not_lt.mpr hp.le]
    · have hm' : (A : ℤ) * n + B < 0 := by omega
      simp [hp, hm']
  rw [hsplit]
  linarith only [hplus', hnegative']

end Erdos287.AffineDivisorMean
