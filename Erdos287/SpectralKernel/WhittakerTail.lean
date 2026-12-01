import Erdos287.SpectralKernel.Whittaker
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential tails of the actual physical Bessel solution and its derivative. -/

namespace Erdos287.SpectralKernel

noncomputable section

open Filter Set
open scoped Topology

theorem whittaker_exponential_upper (r : ℝ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hay : 1 ≤ a * y) :
    |whittaker r a y| ≤ y ^ (1 / 2 : ℝ) * K r (1 / 2) * Real.exp (-a * y / 2) := by
  rw [abs_of_pos (whittaker_pos r ha hy)]
  have hh := mul_le_mul_of_nonneg_left (K_exponential_upper r hay) (Real.rpow_nonneg hy.le (1 / 2 : ℝ))
  simpa only [whittaker, mul_assoc, mul_comm (Real.exp _), neg_mul] using hh

theorem whittakerDerivative_exponential_upper {r a y : ℝ} (hr : 0 ≤ r)
    (ha : 0 < a) (hy : 1 ≤ y) (hay : 1 ≤ a * y) :
    |whittakerDerivative r a y| ≤ y ^ (1 / 2 : ℝ) *
      (K r (1 / 2) + a * K (r + 1) (1 / 2)) * Real.exp (-a * y / 2) := by
  have hy0 : 0 < y := by linarith
  have hK := K_exponential_upper r hay
  have hD := firstDerivative_exponential_upper hr hay
  have hd := mul_le_mul_of_nonneg_left hD ha.le
  have hdiv : K r (a * y) / (2 * y) ≤ K r (a * y) :=
    div_le_self (K_pos r (mul_pos ha hy0)).le (by linarith)
  have hinner : |K r (a * y) / (2 * y) + a * firstDerivative r (a * y)| ≤
      (K r (1 / 2) + a * K (r + 1) (1 / 2)) * Real.exp (-(a * y) / 2) := by
    calc
      _ ≤ |K r (a * y) / (2 * y)| + |a * firstDerivative r (a * y)| := abs_add_le _ _
      _ = K r (a * y) / (2 * y) + a * |firstDerivative r (a * y)| := by
        rw [abs_of_pos (div_pos (K_pos r (mul_pos ha hy0)) (by positivity)), abs_mul, abs_of_pos ha]
      _ ≤ _ := by nlinarith only [hdiv, hK, hd]
  rw [whittakerDerivative, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  simpa only [mul_assoc, neg_mul] using mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hy0.le _)

theorem tendsto_rpow_mul_whittaker (r p : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y ^ p * whittaker r a y) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1 / 2) (a / 2)
    (by positivity)).mul_const (K r (1 / 2))
  have hm : Tendsto (fun y : ℝ => y ^ (p + 1 / 2) * K r (1 / 2) * Real.exp (-a * y / 2))
      atTop (𝓝 0) := by
    convert! hlim using 1
    · funext y
      rw [show -(a / 2) * y = -a * y / 2 by ring]
      ring
    · simp
  apply squeeze_zero_norm' ?_ hm
  have hlarge : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ 1 ≤ a * y := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / a))] with y hy
    refine ⟨(le_max_left _ _).trans hy, ?_⟩
    simpa only [mul_comm] using (div_le_iff₀ ha).mp ((le_max_right _ _).trans hy)
  filter_upwards [hlarge] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have hh := mul_le_mul_of_nonneg_left (whittaker_exponential_upper r ha hy0 hy.2)
    (Real.rpow_nonneg hy0.le p)
  rw [Real.rpow_add hy0]
  convert hh using 1 <;> ring

theorem tendsto_rpow_mul_whittakerDerivative {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun y : ℝ => y ^ p * whittakerDerivative r a y) atTop (𝓝 0) := by
  let C := K r (1 / 2) + a * K (r + 1) (1 / 2)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1 / 2) (a / 2)
    (by positivity)).mul_const C
  have hm : Tendsto (fun y : ℝ => y ^ (p + 1 / 2) * C * Real.exp (-a * y / 2))
      atTop (𝓝 0) := by
    convert! hlim using 1
    · funext y
      rw [show -(a / 2) * y = -a * y / 2 by ring]
      ring
    · simp
  apply squeeze_zero_norm' ?_ hm
  have hlarge : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ 1 ≤ a * y := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / a))] with y hy
    refine ⟨(le_max_left _ _).trans hy, ?_⟩
    simpa only [mul_comm] using (div_le_iff₀ ha).mp ((le_max_right _ _).trans hy)
  filter_upwards [hlarge] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have hh := mul_le_mul_of_nonneg_left (whittakerDerivative_exponential_upper hr ha hy.1 hy.2)
    (Real.rpow_nonneg hy0.le p)
  rw [Real.rpow_add hy0]
  convert hh using 1 <;> ring

end

end Erdos287.SpectralKernel
