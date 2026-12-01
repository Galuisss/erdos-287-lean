import Erdos287.ClassicalDI.IntervalMean.RectangleGlobal

/-! Closed arithmetic budget for the complete twisted rectangle mean. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

def rectangleBudget (K M N : ℕ) : ℝ :=
  (M : ℝ) * N + (divisorMaximum K : ℝ) *
    (2 * M * N * (1 + Real.log K) +
      4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2)

theorem rectangleBudget_nonneg {K : ℕ} (hK : 0 < K) (M N : ℕ) :
    0 ≤ rectangleBudget K M N := by
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  unfold rectangleBudget
  positivity

theorem divisorMaximum_ge_one {K : ℕ} (hK : 0 < K) : 1 ≤ (divisorMaximum K : ℝ) := by
  have h := divisor_card_le_maximum (by norm_num : 0 < (1 : ℕ)) hK
  simpa using (Nat.cast_le.mpr h : ((Nat.divisors 1).card : ℝ) ≤ (divisorMaximum K : ℝ))

theorem rectangleBudget_bound {K : ℕ} (hK : 0 < K) (M N : ℕ) :
    rectangleBudget K M N ≤ 4 * (divisorMaximum K : ℝ) * (divisorMaximum (5 * K ^ 2) : ℝ) *
      ((M : ℝ) * N + K) * (1 + Real.log K) ^ 2 := by
  let T : ℝ := divisorMaximum K
  let U : ℝ := divisorMaximum (5 * K ^ 2)
  let H : ℝ := 1 + Real.log K
  let m : ℝ := (M : ℝ) * N
  let X : ℝ := T * U * H ^ 2
  have hT : 1 ≤ T := divisorMaximum_ge_one hK
  have hU : 1 ≤ U := divisorMaximum_ge_one (by positivity)
  have hH : 1 ≤ H := by
    have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
    dsimp only [H]
    linarith
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hX : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT hU) hH2
  have hHU : H ≤ U * H ^ 2 := by
    have h1 : H ≤ H ^ 2 := by nlinarith [hH]
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) hU)
  have hfirst : m ≤ X * m := le_mul_of_one_le_left hm hX
  have hsecond : 2 * T * m * H ≤ 2 * X * m := by
    have h := mul_le_mul_of_nonneg_left hHU (by positivity : 0 ≤ 2 * T * m)
    convert h using 1 <;> dsimp only [X] <;> ring
  calc
    _ = m + 2 * T * m * H + 4 * X * K := by dsimp only [rectangleBudget, T, U, H, m, X]; ring
    _ ≤ X * m + 2 * X * m + 4 * X * K := by linarith
    _ ≤ 4 * X * (m + K) := by nlinarith [mul_nonneg (zero_le_one.trans hX) hm]
    _ = _ := by dsimp only [T, U, H, m, X]; ring

theorem twistFactor_half_le (t : ℝ) : twistFactor (-(t / 2)) ≤ 1 + |t| := by
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold twistFactor
  rw [abs_neg, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg t]

theorem complete_rectangle_frequency_bound {K : ℕ} (hK : 0 < K) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ SpectralProbe.positiveLevelRange K, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) ≤
      (1 + |t|) ^ 2 * rectangleBudget K M N := by
  have h := complete_twisted_rectangle_mean hK hA hB M N (-(t / 2)) hM hN
  have ht : 0 ≤ twistFactor (-(t / 2)) := zero_le_one.trans (twistFactor_ge_one _)
  have hp := pow_le_pow_left₀ ht (twistFactor_half_le t) 2
  have hpoly : 1 ≤ (1 + |t|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg t])
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  apply h.trans
  unfold rectangleBudget
  have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (M : ℝ) * N)
  have hb := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (divisorMaximum K : ℝ) *
      (2 * M * N * (1 + Real.log K) + 4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2))
  nlinarith

end
end Erdos287.ClassicalDI.IntervalMean
