import Erdos287.KuznetsovRadial.SameSignNeumannPetersson
import Erdos287.KuznetsovRadial.SameSignRadialFourier
import Erdos287.KuznetsovRadial.SameSignTestOrder

/-! Exact cancellation of the ordinary Neumann diagonal by the native radius-one Hankel mass. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def diagonalLogTest {Y : ℝ} (g : LogTest Y) : LogTest Y where
  profile u := (Real.exp u : ℂ) * g.profile u
  smooth := (Complex.ofRealCLM.contDiff.comp contDiff_id.exp).mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro hh; exact hu (by simp only [hh, mul_zero]))

lemma besselIntegral_inverse_diagonal {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    besselIntegral (inversePhysicalLogTest (diagonalLogTest g)) ν = besselIntegral g ν := by
  unfold besselIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [inversePhysicalLogTest, diagonalLogTest]
  have he : (Real.exp (-u) : ℂ) * (Real.exp u : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [← mul_assoc (Real.exp (-u) : ℂ), he, one_mul]

lemma besselIntegral_odd_diagonal_recurrence {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    (2 * ((2 * k + 1 : ℕ) : ℂ)) * besselIntegral g ((2 * k + 1 : ℕ) : ℂ) =
      besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ) +
        besselIntegral (diagonalLogTest g) ((2 * k + 2 : ℕ) : ℂ) := by
  have hh := besselIntegral_order_recurrence (diagonalLogTest g) ((2 * k : ℕ) : ℂ)
  rw [besselIntegral_inverse_diagonal,
    show ((2 * k : ℕ) : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    show ((2 * k : ℕ) : ℂ) + 2 = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring] at hh
  linear_combination -hh

def neumannDiagonalTail {Y : ℝ} (g : LogTest Y) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) / (2 * Real.pi : ℂ) *
    besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)

lemma neumannPeterssonWeight_eq_tail_sub {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    neumannPeterssonWeight g k = neumannDiagonalTail g k - neumannDiagonalTail g (k + 1) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : (-Complex.I) ^ (2 * (k + 1)) = (-1 : ℂ) ^ (k + 1) := by
    rw [pow_mul]
    norm_num
  have hn : 2 * (k + 1) = 2 * k + 2 := by omega
  have hh := besselIntegral_odd_diagonal_recurrence g k
  unfold neumannPeterssonWeight neumannDiagonalTail
  rw [hp, holomorphicTransform_eq_logIntegral]
  change ((2 * k + 1 : ℕ) : ℂ) / Real.pi * (-1 : ℂ) ^ (k + 1) *
      besselIntegral g ((2 * k + 1 : ℕ) : ℂ) = _
  rw [hn, show (-1 : ℂ) ^ (k + 1 + 1) = -((-1 : ℂ) ^ (k + 1)) by rw [pow_succ]; ring]
  field_simp
  linear_combination hh

lemma norm_neumannDiagonalTail_le {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    ‖neumannDiagonalTail g k‖ ≤ (derivativeBudget (diagonalLogTest g) / Real.pi) * (1 / 100 : ℝ) ^ k := by
  have hh := holomorphicTransform_upper (diagonalLogTest g) (2 * k)
  rw [holomorphicTransform_eq_logIntegral] at hh
  change ‖besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)‖ ≤ _ at hh
  have hf : (1 : ℝ) ≤ (2 * k).factorial := by exact_mod_cast Nat.factorial_pos (2 * k)
  have hp : (1 / 100 : ℝ) ^ (2 * k) ≤ (1 / 100 : ℝ) ^ k := by
    rw [show 2 * k = k + k by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hD := derivativeBudget_nonneg (diagonalLogTest g)
  have hi : ‖besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)‖ ≤
      2 * derivativeBudget (diagonalLogTest g) * (1 / 100 : ℝ) ^ k :=
    hh.trans ((div_le_self (by positivity) hf).trans (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [neumannDiagonalTail, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / (2 * Real.pi))).trans_eq
  ring

lemma tendsto_neumannDiagonalTail {Y : ℝ} (g : LogTest Y) :
    Tendsto (neumannDiagonalTail g) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1)).const_mul
      (derivativeBudget (diagonalLogTest g) / Real.pi)
  simp only [mul_zero] at hh
  exact squeeze_zero_norm (norm_neumannDiagonalTail_le g) hh

lemma neumannDiagonal_eq_tail_zero {Y : ℝ} (g : LogTest Y) :
    neumannDiagonal g = neumannDiagonalTail g 0 := by
  have he (N : ℕ) : (∑ k ∈ Finset.range N, neumannPeterssonWeight g k) =
      neumannDiagonalTail g 0 - neumannDiagonalTail g N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, neumannPeterssonWeight_eq_tail_sub]
      ring
  have ht := (summable_norm_neumannPeterssonWeight g).of_norm.hasSum.tendsto_sum_nat
  have hz := (tendsto_const_nhds : Tendsto (fun _ : ℕ => neumannDiagonalTail g 0)
    atTop (𝓝 (neumannDiagonalTail g 0))).sub (tendsto_neumannDiagonalTail g)
  simp only [sub_zero] at hz
  exact tendsto_nhds_unique ht (by simpa only [he] using hz)

lemma besselIntegral_diagonal_zero_eq_hankel {Y : ℝ} (g : LogTest Y) :
    besselIntegral (diagonalLogTest g) 0 = hankelSourceTransform g 1 := by
  rw [hankelSourceTransform]
  simp only [Complex.ofReal_one, one_mul]
  rw [← integral_comp_exp (fun x : ℝ => nativeJNat 0 x * g.physical x)]
  unfold besselIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [diagonalLogTest]
  rw [LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Complex.real_smul]
  simp only [nativeJNat, Nat.cast_zero]
  ring

/-- The exact ordinary diagonal required by the all-weight same-sign trace. -/
theorem neumannDiagonal_eq_hankelSource {Y : ℝ} (g : LogTest Y) :
    neumannDiagonal g = -hankelSourceTransform g 1 / (2 * Real.pi : ℂ) := by
  rw [neumannDiagonal_eq_tail_zero, neumannDiagonalTail]
  norm_num only [zero_add, pow_one, mul_zero, Nat.cast_zero]
  rw [besselIntegral_diagonal_zero_eq_hankel]
  ring

end
end Erdos287.KuznetsovRadial
