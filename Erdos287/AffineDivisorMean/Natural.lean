import Erdos287.AffineDivisorMean.Product

/-! Canonical grouping order and the natural-intercept specialization. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

@[simp] theorem affineNat_natCast (A B n : ℕ) : affineNat A (B : ℤ) n = A * n + B := by
  simp only [affineNat, ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]

theorem affine_product_moment_explicit {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A : ι → ℕ) (B : ι → ℤ) (hA : ∀ j ∈ J, 0 < A j)
    (N Y q h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1)
    (hpositive : ∀ j ∈ J, ∀ n ∈ Finset.Ioc N (N + Y), 0 < (A j : ℤ) * n + B j)
    (hupper : ∀ j ∈ J, ∀ n ∈ Finset.Ioc N (N + Y), (((A j : ℤ) * n + B j : ℤ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a),
      ∏ j ∈ J, ((affineNat (A j) (B j) n).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
        (∏ j ∈ J, ((A j * q).divisors.card : ℝ) ^
          (ProgressionDivisors.groupingOrder α * (h * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (ProgressionDivisors.groupingOrder α * (h * J.card))) :=
  affine_product_moment J hJ A B hA N Y q _ h a hX hα hα'
    (ProgressionDivisors.groupingOrder_gt α) hpositive hupper hdensity

/-- Positive natural affine factors need only an upper bound at the interval's right endpoint. -/
theorem affine_product_moment_nat {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A B : ι → ℕ) (hA : ∀ j ∈ J, 0 < A j)
    (N Y q h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1)
    (hupper : ∀ j ∈ J, ((A j * (N + Y) + B j : ℕ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a),
      ∏ j ∈ J, ((A j * n + B j).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
        (∏ j ∈ J, ((A j * q).divisors.card : ℝ) ^
          (ProgressionDivisors.groupingOrder α * (h * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (ProgressionDivisors.groupingOrder α * (h * J.card))) := by
  have hp : ∀ j ∈ J, ∀ n ∈ Finset.Ioc N (N + Y), 0 < (A j : ℤ) * n + (B j : ℤ) := by
    intro j hj n hn
    have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    exact_mod_cast Nat.add_pos_left (Nat.mul_pos (hA j hj) hnpos) (B j)
  have hu : ∀ j ∈ J, ∀ n ∈ Finset.Ioc N (N + Y),
      (((A j : ℤ) * n + (B j : ℤ) : ℤ) : ℝ) ≤ X := by
    intro j hj n hn
    have hh : A j * n + B j ≤ A j * (N + Y) + B j :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (A j) (Finset.mem_Ioc.mp hn).2) (B j)
    have hh' : ((A j * n + B j : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hh).trans (hupper j hj)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hh'
  simpa only [affineNat_natCast] using
    affine_product_moment_explicit J hJ A (fun j => (B j : ℤ)) hA N Y q h a hX hα hα' hp hu hdensity

end Erdos287.AffineDivisorMean
