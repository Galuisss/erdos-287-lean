import Erdos287.BesselSeries.Bounds

/-! The factorial-square coefficient majorant from the source. -/

namespace Erdos287.BesselSeries

noncomputable section

lemma three_quarters_factor_le_norm {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) (n : ℕ) :
    (3 / 4 : ℝ) * (n + 1) ≤ ‖(n : ℂ) + 1 + z‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + z)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma factorial_product_le_norm {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) (n : ℕ) :
    (3 / 4 : ℝ) ^ n * n.factorial ≤ ‖orderProduct z n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderProduct_succ, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    calc
      _ = ((3 / 4 : ℝ) ^ n * n.factorial) * ((3 / 4 : ℝ) * (n + 1)) := by ring
      _ ≤ _ := mul_le_mul ih (three_quarters_factor_le_norm hz n) (by positivity)
        (norm_nonneg _)

/-- The source's exact factorial-square majorant, uniform for `Re z ≥ −1/4`. -/
theorem norm_term_le_factorial {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖term w z n‖ ≤ (4 * ‖w‖ / 3) ^ n / (n.factorial : ℝ) ^ 2 := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp := factorial_product_le_norm hz n
  calc
    _ = ‖w‖ ^ n / ((n.factorial : ℝ) * ‖orderProduct z n‖) := by
      simp [term, norm_pow]
    _ ≤ ‖w‖ ^ n / ((n.factorial : ℝ) * ((3 / 4 : ℝ) ^ n * n.factorial)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hp hf.le)
    _ = _ := by
      rw [show 4 * ‖w‖ / 3 = ‖w‖ / (3 / 4) by ring, div_pow ‖w‖ (3 / 4 : ℝ) n, div_div]
      congr 1
      ring

end
end Erdos287.BesselSeries
