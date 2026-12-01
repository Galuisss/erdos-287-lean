import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FibreParseval

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem masked_product_norm_sq_le (p : Prop) [Decidable p] (q : ℕ)
    (x y z : ℂ) (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖(if p then x * star y * (q : ℂ)⁻¹ * z else 0)‖ ^ 2 ≤
      (R / (q : ℝ)) ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  split_ifs with hp
  · have hn : ‖x * star y * (q : ℂ)⁻¹ * z‖ ≤ R / (q : ℝ) * ‖x‖ * ‖y‖ := by
      simp only [norm_mul, norm_star, norm_inv, Complex.norm_natCast]
      calc
        _ ≤ ‖x‖ * ‖y‖ * (q : ℝ)⁻¹ * R := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; ring
    apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq
    ring
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem graph_matrix_energy_le (I J : Finset ℕ) (W : ℕ → ℕ → ℂ)
    (β γ : ℕ → ℂ) (d : ℕ) (C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hgraph : ∀ m ∈ I, ∀ n ∈ J, W m n ≠ 0 → m = n + d)
    (hW : ∀ m ∈ I, ∀ n ∈ J, ‖W m n‖ ^ 2 ≤ C * ‖β m‖ ^ 2 * ‖γ n‖ ^ 2)
    (hγ : ∀ n ∈ J, ‖γ n‖ ^ 2 ≤ E) :
    (∑ m ∈ I, ∑ n ∈ J, ‖W m n‖ ^ 2) ≤ C * E * ∑ m ∈ I, ‖β m‖ ^ 2 := by
  have hrow (m : ℕ) (hm : m ∈ I) :
      (∑ n ∈ J, ‖W m n‖ ^ 2) ≤ C * E * ‖β m‖ ^ 2 := by
    calc
      _ ≤ ∑ n ∈ J, if n = m - d then C * E * ‖β m‖ ^ 2 else 0 := by
        apply sum_le_sum
        intro n hn
        by_cases he : n = m - d
        · rw [ite_eq_left he]
          exact (hW m hm n hn).trans
            ((mul_le_mul_of_nonneg_left (hγ n hn) (mul_nonneg hC (sq_nonneg _))).trans_eq (by ring))
        · have hz : W m n = 0 := by
            by_contra hz
            have hp := hgraph m hm n hn hz
            exact he (by omega)
          simp only [ite_eq_right he, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]
      _ ≤ _ := by
        rw [sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity
  calc
    _ ≤ ∑ m ∈ I, C * E * ‖β m‖ ^ 2 := sum_le_sum hrow
    _ = _ := (mul_sum _ _ _).symm

end

end Erdos287.PairPrimeMoment
