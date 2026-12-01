import Erdos287.AffineDivisorMean.Holder

/-! Completely explicit means for products of actual affine divisor powers. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

theorem affine_product_moment_on_set {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A : ι → ℕ) (B : ι → ℤ) (hA : ∀ j ∈ J, 0 < A j)
    (S : Finset ℕ) (N Y q m h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y)) (hclass : ∀ n ∈ S, (n : ZMod q) = a)
    (hpositive : ∀ j ∈ J, ∀ n ∈ S, 0 < (A j : ℤ) * n + B j)
    (hupper : ∀ j ∈ J, ∀ n ∈ S, (((A j : ℤ) * n + B j : ℤ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ S, ∏ j ∈ J, ((affineNat (A j) (B j) n).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
        (∏ j ∈ J, ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (m * (h * J.card))) := by
  let C := (2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
    (1 + Real.log X) ^ (2 ^ (m * (h * J.card)))
  let w : ι → ℝ := fun j => ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw (j : ι) (hj : j ∈ J) : 1 ≤ w j := by
    have hAq : A j * q ≠ 0 := Nat.mul_ne_zero (hA j hj).ne' (NeZero.ne q)
    have hτ : (1 : ℝ) ≤ (A j * q).divisors.card := by
      exact_mod_cast (Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hAq⟩)
    exact one_le_pow₀ hτ
  have hmom (j : ι) (hj : j ∈ J) :
      (∑ n ∈ S, (((affineNat (A j) (B j) n).divisors.card : ℝ) ^ h) ^ J.card) ≤ C * w j := by
    calc
      _ = ∑ n ∈ S, ((affineNat (A j) (B j) n).divisors.card : ℝ) ^ (h * J.card) := by simp only [← pow_mul]
      _ ≤ (2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
          ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1) *
            (1 + Real.log X) ^ (2 ^ (m * (h * J.card))) :=
        affine_moment_on_set S N Y q (A j) m (h * J.card) (B j) a (hA j hj) hX hα hα' hm
          hinterval hclass (hpositive j hj) (hupper j hj) hdensity
      _ = _ := by dsimp [C, w]; ring
  have hh := sum_prod_le_uniform_product J hJ S
    (fun j n => ((affineNat (A j) (B j) n).divisors.card : ℝ) ^ h) w hC
    (fun _ _ _ _ => by positivity) hw hmom
  apply hh.trans_eq
  dsimp [C, w]
  ring

/-- The one-variable product moment in a full natural progression, with signed intercepts. -/
theorem affine_product_moment {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A : ι → ℕ) (B : ι → ℤ) (hA : ∀ j ∈ J, 0 < A j)
    (N Y q m h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hpositive : ∀ j ∈ J, ∀ n ∈ Finset.Ioc N (N + Y), 0 < (A j : ℤ) * n + B j)
    (hupper : ∀ j ∈ J, ∀ n ∈ Finset.Ioc N (N + Y), (((A j : ℤ) * n + B j : ℤ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a),
      ∏ j ∈ J, ((affineNat (A j) (B j) n).divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
        (∏ j ∈ J, ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (m * (h * J.card))) :=
  affine_product_moment_on_set J hJ A B hA _ N Y q m h a hX hα hα' hm
    (Finset.filter_subset _ _) (fun _ hn => (Finset.mem_filter.mp hn).2)
    (fun j hj n hn => hpositive j hj n (Finset.mem_filter.mp hn).1)
    (fun j hj n hn => hupper j hj n (Finset.mem_filter.mp hn).1) hdensity

end Erdos287.AffineDivisorMean
