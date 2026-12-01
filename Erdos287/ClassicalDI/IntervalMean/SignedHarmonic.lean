import Erdos287.ClassicalDI.IntervalMean.InverseFibres
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The signed reciprocal sum that pays both inverse-representative columns. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

def signedRange (K : ℕ) : Finset ℤ :=
  ((Icc 1 K).image (fun n : ℕ => (n : ℤ))) ∪
    ((Icc 1 K).image (fun n : ℕ => -(n : ℤ)))

theorem mem_signedRange {K : ℕ} {x : ℤ} : x ∈ signedRange K ↔ 0 < x.natAbs ∧ x.natAbs ≤ K := by
  simp only [signedRange, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    all_goals
      simpa only [Int.natAbs_natCast, Int.natAbs_neg] using
        (show 0 < n ∧ n ≤ K from ⟨by omega, hn.2⟩)
  · intro hx
    rcases Int.natAbs_eq x with h | h
    · left
      exact ⟨x.natAbs, hx, h.symm⟩
    · right
      refine ⟨x.natAbs, hx, ?_⟩
      omega

theorem signedRange_reciprocal (K : ℕ) :
    (∑ x ∈ signedRange K, (x.natAbs : ℝ)⁻¹) = 2 * (harmonic K : ℝ) := by
  have hd : Disjoint ((Icc 1 K).image (fun n : ℕ => (n : ℤ)))
      ((Icc 1 K).image (fun n : ℕ => -(n : ℤ))) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨m, hm, he⟩ := mem_image.mp hy
    have hn' := (mem_Icc.mp hn).1
    have hm' := (mem_Icc.mp hm).1
    omega
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
  have hn : Function.Injective (fun n : ℕ => -(n : ℤ)) := neg_injective.comp Int.ofNat_injective
  unfold signedRange
  rw [sum_union hd, sum_image (fun _ _ _ _ h => hi h), sum_image (fun _ _ _ _ h => hn h)]
  simp only [Int.natAbs_natCast, Int.natAbs_neg]
  rw [harmonic_eq_sum_Icc]
  push_cast
  ring

theorem signedRange_reciprocal_bound (K : ℕ) :
    (∑ x ∈ signedRange K, (x.natAbs : ℝ)⁻¹) ≤ 2 * (1 + Real.log K) := by
  rw [signedRange_reciprocal]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num)

theorem fibre_sum_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (f : ι → κ) (w : κ → ℝ) {C : ℝ}
    (hmap : ∀ x ∈ S, f x ∈ T) (hw : ∀ y ∈ T, 0 ≤ w y)
    (hcard : ∀ y ∈ T, ((S.filter (fun x => f x = y)).card : ℝ) ≤ C) :
    (∑ x ∈ S, w (f x)) ≤ C * ∑ y ∈ T, w y := by
  rw [← sum_fiberwise_of_maps_to' hmap w]
  calc
    _ = ∑ y ∈ T, ((S.filter (fun x => f x = y)).card : ℝ) * w y := by
      apply sum_congr rfl
      intro y hy
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ T, C * w y := sum_le_sum (fun y hy => mul_le_mul_of_nonneg_right (hcard y hy) (hw y hy))
    _ = _ := (mul_sum ..).symm

end
end Erdos287.ClassicalDI.IntervalMean
