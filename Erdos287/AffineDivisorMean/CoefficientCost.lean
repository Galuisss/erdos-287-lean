import Erdos287.AffineDivisorMean.Natural

/-! Explicit fixed-coefficient costs for the affine factors in a dispersion column. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

theorem slope_divisor_cost (A D u s : ℕ) (_hA : 0 < A) (hu : 0 < u) (hs : 0 < s)
    (hdiv : ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ A ∣ c * u * s) :
    (A.divisors.card : ℝ) ≤ (D : ℝ) * u.divisors.card * s.divisors.card := by
  obtain ⟨c, hc, hcD, hAc⟩ := hdiv
  have hmono := ProgressionDivisors.divisor_card_le_of_dvd (by positivity : c * u * s ≠ 0) hAc
  have hh : A.divisors.card ≤ D * u.divisors.card * s.divisors.card := by
    calc
      _ ≤ (c * u * s).divisors.card := hmono
      _ ≤ (c * u).divisors.card * s.divisors.card := ProgressionDivisors.card_divisors_mul_le _ _
      _ ≤ (c.divisors.card * u.divisors.card) * s.divisors.card :=
        Nat.mul_le_mul_right _ (ProgressionDivisors.card_divisors_mul_le _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.card_divisors_le_self c).trans hcD))
  exact_mod_cast hh

theorem sum_divisor_pow_log_scale (r M : ℕ) {X : ℝ} (_hX : 1 ≤ X) (hM : (M : ℝ) ≤ X) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r) ≤ (M : ℝ) * (1 + Real.log X) ^ (2 ^ r) := by
  by_cases hM0 : M = 0
  · subst M
    simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlogX : Real.log M ≤ Real.log X := Real.log_le_log (by linarith) hM
  have hh := ProgressionDivisors.sum_divisor_pow_div_le_real r hM1
  simp only [Nat.floor_natCast] at hh
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * ((n.divisors.card : ℝ) ^ r / n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hle : (n : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hb := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ r / n)
      rw [mul_div_cancel₀ _ hnpos.ne'] at hb
      simpa only [mul_comm] using hb
    _ = (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ (2 ^ r) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)
    _ ≤ _ := by gcongr

theorem affine_column_moment_uniform {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (A : ι → ℕ) (B : ι → ℤ) (hA : ∀ j ∈ J, 0 < A j)
    (S : Finset ℕ) (N Y m H : ℕ) {X α Z : ℝ}
    (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y))
    (hpositive : ∀ j ∈ J, ∀ n ∈ S, 0 < (A j : ℤ) * n + B j)
    (hupper : ∀ j ∈ J, ∀ n ∈ S, (((A j : ℤ) * n + B j : ℤ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ Y) (_hZ : 0 ≤ Z) (hslope : ∀ j ∈ J, (A j).divisors.card ≤ Z) :
    (∑ n ∈ S, ∏ j ∈ J, ((affineNat (A j) (B j) n).divisors.card : ℝ) ^ H) ≤
      ((2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) *
        (1 + Real.log X) ^ (2 ^ (m * (H * J.card)))) * Y *
          Z ^ ((m * (H * J.card) + 1) * J.card) := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  have hprod : (∏ j ∈ J, ((A j).divisors.card : ℝ) ^ (m * (H * J.card) + 1)) ≤
      Z ^ ((m * (H * J.card) + 1) * J.card) := by
    calc
      _ ≤ ∏ _j ∈ J, Z ^ (m * (H * J.card) + 1) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => pow_le_pow_left₀ (Nat.cast_nonneg _) (hslope j hj) _)
      _ = _ := by rw [Finset.prod_const, ← pow_mul]
  have hh := affine_product_moment_on_set J hJ A B hA S N Y 1 m H (0 : ZMod 1)
    hX hα hα' hm hinterval (fun _ _ => Subsingleton.elim _ _)
    hpositive hupper (by simpa only [Nat.cast_one, div_one] using hdensity)
  simp only [Nat.mul_one, Nat.cast_one, div_one] at hh
  calc
    _ ≤ (2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) * (Y : ℝ) *
        (∏ j ∈ J, ((A j).divisors.card : ℝ) ^ (m * (H * J.card) + 1)) *
          (1 + Real.log X) ^ (2 ^ (m * (H * J.card))) := hh
    _ ≤ (2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) * (Y : ℝ) *
        Z ^ ((m * (H * J.card) + 1) * J.card) *
          (1 + Real.log X) ^ (2 ^ (m * (H * J.card))) := by gcongr
    _ = _ := by ring

end Erdos287.AffineDivisorMean
