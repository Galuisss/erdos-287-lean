import Erdos287.AffineDivisorMean.AffineImage

/-! The equal-exponent finite Hölder bound with explicit coefficient majorants. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

theorem prod_le_average_powers {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (f : ι → ℝ) (hf : ∀ j ∈ J, 0 ≤ f j) :
    (∏ j ∈ J, f j) ≤ (1 / (J.card : ℝ)) * (∑ j ∈ J, f j ^ J.card) := by
  have hc : J.card ≠ 0 := (Finset.card_pos.mpr hJ).ne'
  have hcR : (J.card : ℝ) ≠ 0 := by exact_mod_cast hc
  have hw : (∑ _j ∈ J, 1 / (J.card : ℝ)) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hh := Real.geom_mean_le_arith_mean_weighted J (fun _ => 1 / (J.card : ℝ))
    (fun j => f j ^ J.card) (fun _ _ => by positivity) hw (fun j hj => pow_nonneg (hf j hj) _)
  have hleft : (∏ j ∈ J, (f j ^ J.card) ^ (1 / (J.card : ℝ))) = ∏ j ∈ J, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (hf j hj) hc
  rw [hleft, ← Finset.mul_sum] at hh
  exact hh

/-- A finite Hölder/AM-GM averaging bound; all fixed coefficient losses remain explicit. -/
theorem sum_prod_le_uniform_product {ι κ : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (S : Finset κ) (f : ι → κ → ℝ) (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j ∈ J, ∀ n ∈ S, 0 ≤ f j n) (hw : ∀ j ∈ J, 1 ≤ w j)
    (hmoment : ∀ j ∈ J, (∑ n ∈ S, f j n ^ J.card) ≤ C * w j) :
    (∑ n ∈ S, ∏ j ∈ J, f j n) ≤ C * ∏ j ∈ J, w j := by
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hJ).ne'
  have hwprod (j : ι) (hj : j ∈ J) : w j ≤ ∏ i ∈ J, w i := by
    have he : 1 ≤ ∏ i ∈ J.erase j, w i :=
      Finset.one_le_prod₀ (fun i hi => hw i (Finset.mem_of_mem_erase hi))
    have hh := le_mul_of_one_le_right (show 0 ≤ w j by linarith [hw j hj]) he
    rwa [Finset.mul_prod_erase J w hj] at hh
  calc
    _ ≤ ∑ n ∈ S, (1 / (J.card : ℝ)) * (∑ j ∈ J, f j n ^ J.card) :=
      Finset.sum_le_sum fun n hn => prod_le_average_powers J hJ (fun j => f j n) (fun j hj => hf j hj n hn)
    _ = (1 / (J.card : ℝ)) * (∑ j ∈ J, ∑ n ∈ S, f j n ^ J.card) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / (J.card : ℝ)) * (∑ j ∈ J, C * w j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmoment) (by positivity)
    _ ≤ (1 / (J.card : ℝ)) * (∑ _j ∈ J, C * ∏ i ∈ J, w i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hwprod j hj) hC
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp

end Erdos287.AffineDivisorMean
