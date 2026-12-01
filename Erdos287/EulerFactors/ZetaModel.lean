import Erdos287.ZetaApprox
import Erdos287.BFMCoefficients.MellinCoefficients

/-! The pole approximation at the actual Fourier shifts of the sieve. -/

namespace Erdos287.EulerFactors

noncomputable section

open Complex BFMCoefficients

theorem mellinShift_re {N : ℝ} (hN : 1 < N) (s : ℝ) :
    (mellinShift N s).re = 1 / Real.log N := by
  have hv : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  unfold mellinShift
  simp [Complex.div_re, Complex.normSq_apply]

theorem mellinShift_re_pos {N : ℝ} (hN : 1 < N) (s : ℝ) : 0 < (mellinShift N s).re := by
  rw [mellinShift_re hN s]
  exact one_div_pos.mpr (Real.log_pos hN)

lemma norm_one_add_mul_I (s : ℝ) : ‖(1 : ℂ) + s * I‖ ≤ 1 + |s| := by
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
    _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs]

theorem norm_mellinShift_low_frequency {N s : ℝ} (hN : 1 < N)
    (hv : 1 ≤ Real.log N) (hs : |s| ≤ (Real.log N) ^ (1 / 3 : ℝ)) :
    ‖mellinShift N s‖ ≤ 2 * (Real.log N) ^ (-(2 / 3 : ℝ)) := by
  have hvpos := Real.log_pos hN
  have hp : 1 ≤ (Real.log N) ^ (1 / 3 : ℝ) := Real.one_le_rpow hv (by norm_num)
  rw [mellinShift, norm_div, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
  calc
    _ ≤ (2 * (Real.log N) ^ (1 / 3 : ℝ)) / Real.log N := by
      apply div_le_div_of_nonneg_right _ hvpos.le
      exact (norm_one_add_mul_I s).trans (by linarith)
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log N), mul_assoc,
        ← Real.rpow_add hvpos]
      norm_num

lemma low_frequency_delta_le {v : ℝ} (hv : 4096 ≤ v) :
    2 * v ^ (-(2 / 3 : ℝ)) ≤ 1 / 20 := by
  have hv0 : 0 < v := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hroot : 64 ≤ Real.sqrt v := by
    have h := Real.sqrt_le_sqrt hv
    norm_num at h
    exact h
  have hpow : v ^ (-(2 / 3 : ℝ)) ≤ (Real.sqrt v)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv0.le]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hinv : (Real.sqrt v)⁻¹ ≤ 1 / 64 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) hroot
  linarith

/-- The source's `100 v^(-2/3)` relative error for the genuine zeta coordinate model. -/
theorem low_frequency_zeta_model_error {N s t : ℝ} (hN : 1 < N)
    (hv : 4096 ≤ Real.log N)
    (hs : |s| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (ht : |t| ≤ (Real.log N) ^ (1 / 3 : ℝ)) :
    ‖ZetaApprox.coordinateZetaFactor (mellinShift N s) (mellinShift N t) /
      ZetaApprox.coordinatePoleFactor (mellinShift N s) (mellinShift N t) - 1‖ ≤
        100 * (Real.log N) ^ (-(2 / 3 : ℝ)) := by
  have h := ZetaApprox.coordinateZetaFactor_relative_error
    (mellinShift_re_pos hN s) (mellinShift_re_pos hN t)
    (δ := 2 * (Real.log N) ^ (-(2 / 3 : ℝ))) (by positivity) (low_frequency_delta_le hv)
    (norm_mellinShift_low_frequency hN (by linarith) hs)
    (norm_mellinShift_low_frequency hN (by linarith) ht)
  convert h using 1
  ring

private lemma scaled_pole_identity {v a b : ℂ} (hv : v ≠ 0) (hab : a + b ≠ 0) :
    v * (a / v * (b / v) / (a / v + b / v)) = a * b / (a + b) := by
  rw [← add_div]
  field_simp

/-- The normalized rational coordinate model is controlled by one power of each frequency. -/
theorem norm_scaled_coordinatePoleFactor {N : ℝ} (hN : 1 < N) (s t : ℝ) :
    ‖(Real.log N : ℂ) * ZetaApprox.coordinatePoleFactor (mellinShift N s) (mellinShift N t)‖ ≤
      (1 + |s|) * (1 + |t|) := by
  have hv0 : (Real.log N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hN).ne'
  have hsum : (1 + (s : ℂ) * I) + (1 + (t : ℂ) * I) ≠ 0 := by
    apply ne_zero_of_re_pos
    norm_num
  have hden : 1 ≤ ‖(1 + (s : ℂ) * I) + (1 + (t : ℂ) * I)‖ := by
    have h := Complex.re_le_norm ((1 + (s : ℂ) * I) + (1 + (t : ℂ) * I))
    norm_num at h
    linarith
  rw [ZetaApprox.coordinatePoleFactor, mellinShift, mellinShift, scaled_pole_identity hv0 hsum,
    norm_div, norm_mul]
  calc
    _ ≤ ‖(1 : ℂ) + s * I‖ * ‖(1 : ℂ) + t * I‖ := div_le_self (by positivity) hden
    _ ≤ _ := mul_le_mul (norm_one_add_mul_I s) (norm_one_add_mul_I t)
      (norm_nonneg _) (by positivity)

theorem norm_scaled_pole_tensor {k : ℕ} {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    ‖(Real.log N : ℂ) ^ k *
      ∏ i, ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (t i))‖ ≤
        ∏ i, (1 + |s i|) * (1 + |t i|) := by
  have heq : (Real.log N : ℂ) ^ k *
      (∏ i, ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (t i))) =
      ∏ i, (Real.log N : ℂ) *
        ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (t i)) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heq, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_scaled_coordinatePoleFactor hN (s i) (t i))

end

end Erdos287.EulerFactors
