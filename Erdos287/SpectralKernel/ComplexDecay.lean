import Erdos287.SpectralKernel.ComplexWhittaker

/-! The actual complex Bessel solution decays and has nonzero Cauchy data. -/

namespace Erdos287.SpectralKernel

noncomputable section

open Set Filter
open scoped Topology

theorem complexWhittakerSecond_eq_potential (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    complexWhittakerSecond ν a y =
      ((a : ℂ) ^ 2 + (ν ^ 2 - 1 / 4) / (y : ℂ) ^ 2) * complexWhittaker ν a y := by
  have h := complexWhittaker_eigen_equation ν ha hy
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp [hyc]
  linear_combination 4 * h

theorem tendsto_mul_norm_complexWhittaker (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖complexWhittaker ν a y‖) atTop (𝓝 0) := by
  have hm : Tendsto (fun y : ℝ => y * whittaker ν.re a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittaker ν.re 1 ha
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (norm_complexWhittaker_le ν ha (by linarith)) (by linarith)

theorem tendsto_mul_norm_complexWhittakerDerivative (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖complexWhittakerDerivative ν a y‖) atTop (𝓝 0) := by
  have hm0 : Tendsto (fun y : ℝ => y * whittaker ν.re a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittaker ν.re 1 ha
  have hm1 : Tendsto (fun y : ℝ => y * whittaker (|ν.re| + 1) a y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_whittaker (|ν.re| + 1) 1 ha
  have hm : Tendsto (fun y : ℝ => y * (whittaker ν.re a y + a * whittaker (|ν.re| + 1) a y))
      atTop (𝓝 0) := by
    convert! hm0.add (hm1.const_mul a) using 1
    · funext y
      ring
    · simp
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (norm_complexWhittakerDerivative_le ν ha hy) (by linarith)

theorem complexWhittaker_nontrivial {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    {a : ℝ} (ha : 0 < a) :
    ∃ y : ℝ, 0 < y ∧ (complexWhittaker ν a y ≠ 0 ∨ complexWhittakerDerivative ν a y ≠ 0) := by
  let y : ℝ := 1 / (8 * a)
  have hy : 0 < y := by dsimp [y]; positivity
  have hay : a * y = 1 / 8 := by dsimp [y]; field_simp
  have hp : ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hy (1 / 2 : ℝ)).ne'
  have hW := BesselConnection.wronskian_K_I hν (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4)
  refine ⟨y, hy, ?_⟩
  by_cases hk : BesselTransform.K ν (1 / 8) = 0
  · have hD : BesselConnection.firstDerivative ν (1 / 8) ≠ 0 := by
      intro hdz
      simp only [BesselConnection.wronskian, hk, hdz, zero_mul, sub_self, mul_zero] at hW
      norm_num at hW
    right
    rw [complexWhittakerDerivative, hay, hk, zero_div, zero_add]
    exact mul_ne_zero hp (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hD)
  · left
    rw [complexWhittaker, hay]
    exact mul_ne_zero hp hk

end

end Erdos287.SpectralKernel
