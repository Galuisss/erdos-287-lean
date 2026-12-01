import Erdos287.RootDistributionReduction.ModerateTypeI.HighSchwartzBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

def typeIPowerHeight (N M Q : ℝ) : ℝ :=
  2 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * max 1 (Q / M)

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIPowerHeight_ge_two {N M Q : ℝ} (hN : 1 ≤ N) : 2 ≤ typeIPowerHeight N M Q := by
  have hp : 1 ≤ N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow hN (by norm_num [typeISmoothingExponent])
  have hm : (1 : ℝ) ≤ max 1 (Q / M) := le_max_left _ _
  unfold typeIPowerHeight
  have hh := mul_le_mul hp hm (by norm_num) (by linarith only [hp])
  nlinarith only [hh]

theorem typeIPowerHeight_scaled {N M Q : ℝ} (hN : 0 < N) :
    Q / M ≤ typeIPowerHeight N M Q * N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) := by
  have hc : N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) *
      N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) = 1 := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
  have he : typeIPowerHeight N M Q * N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) = 2 * max 1 (Q / M) := by
    unfold typeIPowerHeight
    calc
      _ = (2 * max 1 (Q / M)) *
          (N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) *
            N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))) := by ring
      _ = _ := by rw [hc, mul_one]
  rw [he]
  have hh := le_max_right (1 : ℝ) (Q / M)
  have hm := le_max_left (1 : ℝ) (Q / M)
  linarith only [hh, hm]

theorem typeIPowerHeight_length {N M Q : ℝ} (hN : 1 ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ)) (hQ : 1 ≤ Q) :
    (M / Q) * typeIPowerHeight N M Q ≤
      2 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * N ^ (3 : ℕ) := by
  have hQ0 : 0 < Q := by linarith
  have hratio : M / Q ≤ N ^ (3 : ℕ) := (div_le_self hM.le hQ).trans hMN
  have hN3 : 1 ≤ N ^ (3 : ℕ) := one_le_pow₀ hN
  have he : (M / Q) * max 1 (Q / M) = max (M / Q) 1 := by
    rw [mul_max_of_nonneg _ _ (div_pos hM hQ0).le, mul_one]
    congr 1
    field_simp
  unfold typeIPowerHeight
  calc
    _ = 2 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * ((M / Q) * max 1 (Q / M)) := by ring
    _ = _ := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le hratio hN3) (by positivity)

theorem typeIPowerHeight_tail_budget_M26 {N M Q A : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (hQ : 1 ≤ Q) (hA : 0 ≤ A)
    (hder : M ^ DICutoff.order * A ≤ M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18)) :
    8 * Q⁻¹ * A * (Q / typeIPowerHeight N M Q) ^ DICutoff.order * typeIPowerHeight N M Q ≤ N ^ (-100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hQ0 : 0 < Q := by linarith
  have hH0 : 0 < typeIPowerHeight N M Q := by linarith only [typeIPowerHeight_ge_two (M := M) (Q := Q) hN1]
  have hraw : A ≤ M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) / M ^ DICutoff.order :=
    (le_div_iff₀ (pow_pos hM _)).mpr (by simpa only [mul_comm] using hder)
  have hs : Q / (M * typeIPowerHeight N M Q) ≤ N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) := by
    rw [← div_div]
    apply (div_le_iff₀ hH0).mpr
    simpa only [mul_comm] using typeIPowerHeight_scaled (M := M) (Q := Q) hN0
  have h16 : (16 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  calc
    _ ≤ 8 * Q⁻¹ * (M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) / M ^ DICutoff.order) *
        (Q / typeIPowerHeight N M Q) ^ DICutoff.order * typeIPowerHeight N M Q := by gcongr
    _ = 8 * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
        (Q / (M * typeIPowerHeight N M Q)) ^ DICutoff.order * ((M / Q) * typeIPowerHeight N M Q) := by
      simp only [div_pow, mul_pow]
      field_simp
    _ ≤ 8 * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
        (N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))) ^ DICutoff.order *
        (2 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * N ^ (3 : ℕ)) := by
      apply mul_le_mul _ (typeIPowerHeight_length hN1 hM hMN hQ) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
    _ = 16 * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18 -
        (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * DICutoff.order +
        (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) + 3) := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_natCast N 3]
      rw [show N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18 -
          (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * DICutoff.order +
          (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) + 3) =
        ((N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
          N ^ (-(2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * DICutoff.order)) *
          N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) * N ^ (3 : ℝ) by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring]
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18 -
        (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * DICutoff.order +
        (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) + 3) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      norm_num [DICutoff.order, typeISmoothingExponent]

end

end Erdos287.PairPrimeMoment
