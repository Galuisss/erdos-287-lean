import Erdos287.BesselSeries.Basic

/-! Absolute convergence and explicit small-argument bounds for the true series. -/

namespace Erdos287.BesselSeries

noncomputable section

open scoped BigOperators Topology

lemma norm_inv_factor_le_two {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    ‖((n : ℂ) + 1 + z)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have h := half_le_norm_factor hz n
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
  simpa using hi

lemma norm_term_le_geometric {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖term w z n‖ ≤ (2 * ‖w‖) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + z)‖ ≤ 2 * ‖w‖ := by
      rw [div_eq_mul_inv _ ((n : ℂ) + 1 + z), norm_mul]
      calc
        ‖w / ((n : ℂ) + 1)‖ * ‖((n : ℂ) + 1 + z)⁻¹‖ ≤ ‖w‖ * 2 := by
          apply mul_le_mul
          · rw [norm_div]
            exact div_le_self (norm_nonneg _) hn
          · exact norm_inv_factor_le_two hz n
          · positivity
          · positivity
        _ = _ := mul_comm _ _
    rw [term_succ, norm_mul]
    calc
      _ ≤ (2 * ‖w‖) ^ n * (2 * ‖w‖) :=
        mul_le_mul ih hdiv (norm_nonneg _) (by positivity)
      _ = _ := (pow_succ _ _).symm

lemma norm_orderSum_le {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    ‖orderSum z n‖ ≤ 2 * n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖((k : ℂ) + 1 + z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (2 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ norm_inv_factor_le_two hz k
    _ = _ := by simp; ring

lemma norm_termDeriv_le {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖termDeriv w z n‖ ≤ 2 * (4 * ‖w‖) ^ n := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = ‖term w z n‖ * ‖orderSum z n‖ := by simp [termDeriv]
    _ ≤ (2 * ‖w‖) ^ n * (2 * n) :=
      mul_le_mul (norm_term_le_geometric hz w n) (norm_orderSum_le hz n)
        (norm_nonneg _) (by positivity)
    _ ≤ (2 * ‖w‖) ^ n * (2 * 2 ^ n) := by gcongr
    _ = 2 * ((2 * ‖w‖) ^ n * 2 ^ n) := by ring
    _ = _ := by rw [← mul_pow]; congr 2; ring

/-- Absolute convergence of the normalized Bessel remainder. -/
theorem summable_norm_term {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 2 * ‖w‖ < 1) : Summable (fun n : ℕ ↦ ‖term w z n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_term_le_geometric hz w) (summable_geometric_of_lt_one (by positivity) hw)

theorem summable_term {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 2 * ‖w‖ < 1) : Summable (term w z) :=
  (summable_norm_term hz hw).of_norm

theorem summable_norm_termDeriv {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 4 * ‖w‖ < 1) : Summable (fun n : ℕ ↦ ‖termDeriv w z n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termDeriv_le hz w) ((summable_geometric_of_lt_one (by positivity) hw).mul_left 2)

theorem norm_remainder_le {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 2 * ‖w‖ < 1) : ‖remainder w z‖ ≤ (2 * ‖w‖) / (1 - 2 * ‖w‖) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖w‖) hw
  have hnorm := (summable_norm_term hz hw).comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  calc
    _ ≤ ∑' n : ℕ, ‖term w z (n + 1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (2 * ‖w‖) ^ (n + 1) :=
      hnorm.tsum_le_tsum (fun n ↦ norm_term_le_geometric hz w (n + 1))
        (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h))
    _ = _ := by
      simp_rw [pow_succ, mul_comm _ (2 * ‖w‖)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw]
      ring

theorem norm_remainderDeriv_le {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 4 * ‖w‖ < 1) :
    ‖remainderDeriv w z‖ ≤ 2 * (4 * ‖w‖) / (1 - 4 * ‖w‖) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 4 * ‖w‖) hw
  have hnorm := (summable_norm_termDeriv hz hw).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)
  calc
    _ ≤ ∑' n : ℕ, ‖termDeriv w z (n + 1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, 2 * (4 * ‖w‖) ^ (n + 1) :=
      hnorm.tsum_le_tsum (fun n ↦ norm_termDeriv_le hz w (n + 1))
        ((hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left 2)
    _ = _ := by
      simp_rw [pow_succ]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hw]
      ring

end
end Erdos287.BesselSeries
