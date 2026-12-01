import Erdos287.KuznetsovRadial.InverseWatsonKernel

/-! Absolutely integrable two-jet bounds for the inverse Watson Fourier kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

lemma inverseWatson_coefficient_bounds {p s : ℝ} (hp : 0 < p) :
    ‖(p : ℂ) * (s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2‖ ≤ p ∧
    ‖(s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 3‖ ≤ 1 ∧
    ‖(p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 3‖ ≤ p ^ 2 ∧
    ‖(p : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 -
      3 * (p : ℂ) * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 4‖ ≤ 4 * p ∧
    ‖3 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 5 -
      1 / (inverseWatsonRoot s : ℂ) ^ 3‖ ≤ 4 := by
  let z := inverseWatsonRoot s
  have hz : 0 < z := inverseWatsonRoot_pos s
  have hz1 : 1 ≤ z := inverseWatsonRoot_ge_one s
  have hs : |s| ≤ z := inverseWatsonRoot_ge_abs s
  have hzpow (j : ℕ) : 1 ≤ z ^ j := one_le_pow₀ hz1
  have hs1 (j : ℕ) (hj : 1 ≤ j) : |s| ≤ z ^ j := by
    apply hs.trans
    simpa only [pow_one] using pow_le_pow_right₀ hz1 hj
  have hs2 (j : ℕ) (hj : 2 ≤ j) : |s| ^ 2 ≤ z ^ j :=
    (pow_le_pow_left₀ (abs_nonneg s) hs 2).trans (pow_le_pow_right₀ hz1 hj)
  have hi (j : ℕ) : 1 / z ^ j ≤ 1 := (div_le_one (pow_pos hz j)).mpr (hzpow j)
  have hdiv1 (j : ℕ) (hj : 1 ≤ j) : |s| / z ^ j ≤ 1 := (div_le_one (pow_pos hz j)).mpr (hs1 j hj)
  have hdiv2 (j : ℕ) (hj : 2 ≤ j) : |s| ^ 2 / z ^ j ≤ 1 := (div_le_one (pow_pos hz j)).mpr (hs2 j hj)
  have h0 : ‖(p : ℂ) * (s : ℂ) / (z : ℂ) ^ 2‖ ≤ p := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hz]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv1 2 (by omega)) hp.le
  have h1 : ‖(s : ℂ) / (z : ℂ) ^ 3‖ ≤ 1 := by
    simpa only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz] using hdiv1 3 (by omega)
  have h2 : ‖(p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (z : ℂ) ^ 3‖ ≤ p ^ 2 := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hz]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv2 3 (by omega)) (sq_nonneg p)
  have h3a : ‖(p : ℂ) / (z : ℂ) ^ 2‖ ≤ p := by
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hz]
    exact (div_le_self hp.le (hzpow 2))
  have h3b : ‖3 * (p : ℂ) * (s : ℂ) ^ 2 / (z : ℂ) ^ 4‖ ≤ 3 * p := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hz]
    norm_num only [show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv2 4 (by omega))
      (show 0 ≤ 3 * p by positivity)
  have h4a : ‖3 * (s : ℂ) ^ 2 / (z : ℂ) ^ 5‖ ≤ 3 := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    norm_num only [show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
    simpa only [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hdiv2 5 (by omega))
      (by norm_num : (0 : ℝ) ≤ 3)
  have h4b : ‖1 / (z : ℂ) ^ 3‖ ≤ 1 := by
    simpa only [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz] using hi 3
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · exact (norm_sub_le _ _).trans (by linarith [h3a, h3b])
  · exact (norm_sub_le _ _).trans (by linarith [h4a, h4b])

theorem inverseWatson_jet_norm_bounds (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    ‖inverseWatsonKernel ν p s‖ ≤ watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖inverseWatsonFirst ν p s‖ ≤ (p + 1) * watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖inverseWatsonSecond ν p s‖ ≤ (p ^ 2 + 4 * p + 4) *
      watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) := by
  obtain ⟨hK, hD, hDD⟩ := inverseWatson_native_uniform_bounds ν hp s
  obtain ⟨h0, h1, h2, h3, h4⟩ := inverseWatson_coefficient_bounds (s := s) hp
  have hz1 := inverseWatsonRoot_ge_one s
  have hz0 := inverseWatsonRoot_pos s
  have hB : 0 ≤ watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) :=
    mul_nonneg (watsonBoundConstant_pos _ hp).le (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [inverseWatsonKernel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
    exact (div_le_self (norm_nonneg _) hz1).trans hK
  · unfold inverseWatsonFirst
    calc
      _ ≤ ‖(p : ℂ) * (s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 *
            BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s)‖ +
          ‖(s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 3 *
            BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)‖ := norm_sub_le _ _
      _ ≤ p * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) +
          1 * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul h0 hD (norm_nonneg _) hp.le)
          (mul_le_mul h1 hK (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  · unfold inverseWatsonSecond
    calc
      _ ≤ ‖((p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 3) *
            BesselConnection.secondDerivative (2 * ν) (p * inverseWatsonRoot s)‖ +
          ‖((p : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 -
            3 * (p : ℂ) * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 4) *
              BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s)‖ +
          ‖(3 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 5 -
            1 / (inverseWatsonRoot s : ℂ) ^ 3) * BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ p ^ 2 * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) +
          (4 * p) * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) +
          4 * (watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|)) := by
        simp only [norm_mul]
        exact add_le_add (add_le_add (mul_le_mul h2 hDD (norm_nonneg _) (sq_nonneg p))
          (mul_le_mul h3 hD (norm_nonneg _) (by positivity)))
          (mul_le_mul h4 hK (norm_nonneg _) (by norm_num))
      _ = _ := by ring

theorem inverseWatson_jet_integrable (ν : ℂ) {p : ℝ} (hp : 0 < p) :
    Integrable (inverseWatsonKernel ν p) ∧ Integrable (inverseWatsonFirst ν p) ∧
      Integrable (inverseWatsonSecond ν p) := by
  have hroot : Continuous inverseWatsonRoot := by unfold inverseWatsonRoot; fun_prop
  have hK := ((continuous_K_cosh (2 * ν) hp).comp Real.continuous_arsinh).measurable
  have hD := ((continuous_KFirst_cosh (2 * ν) hp).comp Real.continuous_arsinh).measurable
  have hDD := ((continuous_KSecond_cosh (2 * ν) hp).comp Real.continuous_arsinh).measurable
  simp only [Function.comp_def, Real.cosh_arsinh] at hK hD hDD
  have hi := integrable_exp_neg_abs (half_pos hp)
  refine ⟨(hi.const_mul (watsonBoundConstant (2 * ν) p)).mono' ?_
      (Eventually.of_forall (fun s => (inverseWatson_jet_norm_bounds ν hp s).1)),
    (hi.const_mul ((p + 1) * watsonBoundConstant (2 * ν) p)).mono' ?_
      (Eventually.of_forall (fun s => (inverseWatson_jet_norm_bounds ν hp s).2.1)),
    (hi.const_mul ((p ^ 2 + 4 * p + 4) * watsonBoundConstant (2 * ν) p)).mono' ?_
      (Eventually.of_forall (fun s => (inverseWatson_jet_norm_bounds ν hp s).2.2))⟩
  all_goals
    apply Measurable.aestronglyMeasurable
    first | unfold inverseWatsonKernel | unfold inverseWatsonFirst | unfold inverseWatsonSecond
    unfold inverseWatsonRoot
    fun_prop

end

end Erdos287.KuznetsovRadial
