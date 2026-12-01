import Erdos287.AffineDivisorMean.AbsoluteMoment
import Erdos287.AffineDivisorMean.CoefficientCost

/-! Absolute affine products require one sign split per moment, independent of the number of factors. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

theorem affine_abs_product_moment_on_set {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A : ι → ℕ) (B : ι → ℤ) (hA : ∀ j ∈ J, 0 < A j)
    (S : Finset ℕ) (N Y q m h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y)) (hclass : ∀ n ∈ S, (n : ZMod q) = a)
    (hnonzero : ∀ j ∈ J, ∀ n ∈ S, (A j : ℤ) * n + B j ≠ 0)
    (hupper : ∀ j ∈ J, ∀ n ∈ S, (((A j : ℤ) * n + B j).natAbs : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ S, ∏ j ∈ J, ((((A j : ℤ) * n + B j).natAbs).divisors.card : ℝ) ^ h) ≤
      2 * ((2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
        (∏ j ∈ J, ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (m * (h * J.card)))) := by
  let C := 2 * ((2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
    (1 + Real.log X) ^ (2 ^ (m * (h * J.card))))
  let w : ι → ℝ := fun j => ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw (j : ι) (hj : j ∈ J) : 1 ≤ w j := by
    have hAq : A j * q ≠ 0 := Nat.mul_ne_zero (hA j hj).ne' (NeZero.ne q)
    have hτ : (1 : ℝ) ≤ (A j * q).divisors.card := by
      exact_mod_cast (Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hAq⟩)
    exact one_le_pow₀ hτ
  have hmom (j : ι) (hj : j ∈ J) :
      (∑ n ∈ S, (((((A j : ℤ) * n + B j).natAbs).divisors.card : ℝ) ^ h) ^ J.card) ≤ C * w j := by
    calc
      _ = ∑ n ∈ S, ((((A j : ℤ) * n + B j).natAbs).divisors.card : ℝ) ^ (h * J.card) := by simp only [← pow_mul]
      _ ≤ 2 * ((2 : ℝ) ^ (1 + 4 * (h * J.card : ℕ) / α) * ((Y : ℝ) / q) *
          ((A j * q).divisors.card : ℝ) ^ (m * (h * J.card) + 1) *
            (1 + Real.log X) ^ (2 ^ (m * (h * J.card)))) :=
        affine_abs_moment_on_set S N Y q (A j) m (h * J.card) (B j) a (hA j hj) hX hα hα' hm
          hinterval hclass (hnonzero j hj) (hupper j hj) hdensity
      _ = _ := by dsimp [C, w]; ring
  have hh := sum_prod_le_uniform_product J hJ S
    (fun j n => ((((A j : ℤ) * n + B j).natAbs).divisors.card : ℝ) ^ h) w hC
    (fun _ _ _ _ => by positivity) hw hmom
  apply hh.trans_eq
  dsimp [C, w]
  ring

theorem affine_column_abs_moment_uniform {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A : ι → ℕ) (B : ι → ℤ) (hA : ∀ j ∈ J, 0 < A j)
    (S : Finset ℕ) (N Y m H : ℕ) {X α Z : ℝ}
    (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y))
    (hnonzero : ∀ j ∈ J, ∀ n ∈ S, (A j : ℤ) * n + B j ≠ 0)
    (hupper : ∀ j ∈ J, ∀ n ∈ S, (((A j : ℤ) * n + B j).natAbs : ℝ) ≤ X)
    (hdensity : X ^ α ≤ Y) (hslope : ∀ j ∈ J, (A j).divisors.card ≤ Z) :
    (∑ n ∈ S, ∏ j ∈ J, ((((A j : ℤ) * n + B j).natAbs).divisors.card : ℝ) ^ H) ≤
      (2 * ((2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) *
        (1 + Real.log X) ^ (2 ^ (m * (H * J.card))))) * Y *
          Z ^ ((m * (H * J.card) + 1) * J.card) := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  have hprod : (∏ j ∈ J, ((A j).divisors.card : ℝ) ^ (m * (H * J.card) + 1)) ≤
      Z ^ ((m * (H * J.card) + 1) * J.card) := by
    calc
      _ ≤ ∏ _j ∈ J, Z ^ (m * (H * J.card) + 1) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => pow_le_pow_left₀ (Nat.cast_nonneg _) (hslope j hj) _)
      _ = _ := by rw [Finset.prod_const, ← pow_mul]
  have hh := affine_abs_product_moment_on_set J hJ A B hA S N Y 1 m H (0 : ZMod 1)
    hX hα hα' hm hinterval (fun _ _ => Subsingleton.elim _ _)
    hnonzero hupper (by simpa only [Nat.cast_one, div_one] using hdensity)
  simp only [Nat.mul_one, Nat.cast_one, div_one] at hh
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) * (Y : ℝ) *
        (∏ j ∈ J, ((A j).divisors.card : ℝ) ^ (m * (H * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (m * (H * J.card)))) := hh
    _ ≤ 2 * ((2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) * (Y : ℝ) *
        Z ^ ((m * (H * J.card) + 1) * J.card) *
          (1 + Real.log X) ^ (2 ^ (m * (H * J.card)))) := by gcongr
    _ = _ := by ring

end Erdos287.AffineDivisorMean
