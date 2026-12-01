import Erdos287.RatioAverage.ConvolutionGeometry
import Erdos287.RoughFactors

/-! Uniform numerical parameters for the longest rough convolution factor. -/

namespace Erdos287.RatioAverage

open scoped Classical

theorem quarter_power_ge_million {v : ℝ} (hv : 1000000000000000000000000 ≤ v) :
    (1000000 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 1000000) (by linarith : 0 ≤ v)
    (by norm_num : (0 : ℝ) < 4)).mpr
  norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  exact hv

theorem longest_factor_analytic_parameters {v T : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hT : 0 < T) (hlog : v / 128 ≤ Real.log T) :
    Real.exp 2000000 ≤ T ∧
      Real.exp (Real.sqrt v) ≤ T ^ (1 / 2000000 : ℝ) ∧
      Real.exp 2 ≤ Real.exp (v ^ (1 / 4 : ℝ)) := by
  have hv0 : 0 ≤ v := by linarith
  have hs0 := Real.sqrt_nonneg v
  have hs : 1000000000000 ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt hv
    norm_num at hh
    exact hh
  have hqlog : Real.sqrt v ≤ Real.log T / 2000000 := by
    nlinarith [Real.sq_sqrt hv0, mul_nonneg hs0 (sub_nonneg.mpr hs)]
  refine ⟨?_, ?_, ?_⟩
  · have hh : 2000000 ≤ Real.log T := by linarith
    simpa only [Real.exp_log hT] using Real.exp_le_exp.mpr hh
  · rw [Real.rpow_def_of_pos hT]
    apply Real.exp_le_exp.mpr
    linarith only [hqlog]
  · exact Real.exp_le_exp.mpr (by have := quarter_power_ge_million hv; linarith)

private theorem one_sub_power_le {T c A : ℝ} (hT : 0 < T) (h : A ≤ Real.log T * c) :
    T ^ (1 - c) ≤ T * Real.exp (-A) := by
  calc
    _ = T ^ (1 : ℝ) * T ^ (-c) := by rw [← Real.rpow_add hT]; congr 1
    _ = T * Real.exp (Real.log T * -c) := by rw [Real.rpow_one, Real.rpow_def_of_pos hT]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hT.le

theorem rough_envelope_longest_budget {v T : ℝ} (d : ℕ)
    (hv : 1000000000000000000000000 ≤ v) (hT : 0 < T)
    (hlog : v / 128 ≤ Real.log T) (hupper : Real.log (2 * T) ≤ v) :
    10 * (1 + Real.log (2 * T)) * RoughFactors.envelope T (Real.exp (v ^ (1 / 4 : ℝ))) d ≤
      20000000000 * T * (2 + v) ^ 21 * b3Decay v * (d.divisors.card : ℝ) ^ 2 := by
  have hv0 : 0 ≤ v := by linarith
  have hv1 : 1 ≤ v := by linarith
  have htpos : 0 < v ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have htupper : v ^ (1 / 4 : ℝ) ≤ v :=
    (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hTone : 1 ≤ T := by
    have hh : 0 ≤ Real.log T := by linarith
    simpa only [Real.exp_log hT] using Real.one_le_exp hh
  have hlog2T0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hpow1 : T ^ (1 - 1 / 200000 : ℝ) ≤ T * Real.exp (-v / 30000000) := by
    rw [show -v / 30000000 = -(v / 30000000) by ring]
    apply one_sub_power_le hT
    linarith only [hlog, hv0]
  have hprod : v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) = v := by
    rw [← Real.rpow_add (by linarith : 0 < v)]
    norm_num
  have hpow2 : T ^ (1 - 1 / (2 * v ^ (1 / 4 : ℝ))) ≤
      T * Real.exp (-(v ^ (3 / 4 : ℝ)) / 300) := by
    rw [show -(v ^ (3 / 4 : ℝ)) / 300 = -(v ^ (3 / 4 : ℝ) / 300) by ring]
    apply one_sub_power_le hT
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * v ^ (1 / 4 : ℝ))).mpr
    nlinarith only [hlog, hprod, hv0]
  have hS : 2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * v ^ (1 / 4 : ℝ))) ≤
      2000 * T * b3Decay v := by
    unfold b3Decay
    nlinarith only [hpow1, hpow2, mul_nonneg hT.le (Real.exp_pos (-(v ^ (3 / 4 : ℝ)) / 300)).le]
  have hL : 0 ≤ 2 + v := by linarith
  have hlogpow : (2 + v ^ (1 / 4 : ℝ)) ^ 20 ≤ (2 + v) ^ 20 := by gcongr
  unfold RoughFactors.envelope RoughFactors.loss
  rw [Real.log_exp]
  calc
    _ ≤ (10 * (2 + v)) *
        ((1000000 * (d.divisors.card : ℝ) ^ 2 * (2 + v) ^ 20) * (2000 * T * b3Decay v)) := by
      apply mul_le_mul
      · linarith only [hupper]
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hlogpow (by positivity)) hS (by positivity) (by positivity)
      · positivity
      · positivity
    _ = _ := by
      rw [show 21 = 1 + 20 from rfl, pow_add, pow_one]
      generalize (2 + v) = L
      ring

end Erdos287.RatioAverage
