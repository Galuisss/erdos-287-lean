import Erdos287.ThresholdBounds
import Erdos287.Moments

/-! Symbolic parameter bounds for the concrete 26-group sieve kernel. -/

namespace Erdos287

noncomputable section

def sieveDelta : ℝ := 1 / 3200

def sieveLambda : ℝ := Real.log sieveDimension

def sieveKernelT : ℝ := (9 / 10) * sieveDelta * sieveLambda / (1 - 1 / (sieveDimension : ℝ))

def sieveKernelH : ℝ := 9 * sieveDelta / (10 * (sieveDimension : ℝ) * sieveLambda)

theorem sieveDimension_cast : (sieveDimension : ℝ) = 26 * (2 : ℝ) ^ 16000000 := by
  simp only [sieveDimension, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem sieveLambda_eq : sieveLambda = Real.log 26 + 16000000 * Real.log 2 := by
  unfold sieveLambda
  rw [sieveDimension_cast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num

theorem sieveLambda_gt : 11040000 < sieveLambda := by
  have h2 : (69 : ℝ) / 100 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have h26 : 0 < Real.log 26 := Real.log_pos (by norm_num)
  rw [sieveLambda_eq]
  nlinarith

theorem sieveKernelT_gt_3105 : 3105 < sieveKernelT := by
  have hk : (26 : ℝ) ≤ (sieveDimension : ℝ) := by exact_mod_cast sieveDimension_ge_26
  have hkpos : 0 < (sieveDimension : ℝ) := by linarith
  have hfrac : 1 / (sieveDimension : ℝ) < 1 := (div_lt_one hkpos).mpr (by linarith)
  have hfracnonneg : 0 ≤ 1 / (sieveDimension : ℝ) := by positivity
  unfold sieveKernelT sieveDelta
  apply (lt_div_iff₀ (by linarith : 0 < 1 - 1 / (sieveDimension : ℝ))).mpr
  nlinarith [sieveLambda_gt]

theorem sieveKernelT_gt : 3100 < sieveKernelT :=
  lt_trans (by norm_num) sieveKernelT_gt_3105

/-- The discarded rectangular mass uses less than one quarter of the kernel error budget. -/
theorem kernel_rectangular_loss_lt : 324 / sieveLambda ^ 2 < kernelRelativeError / 4 := by
  have hlam : 0 < sieveLambda := lt_trans (by norm_num) sieveLambda_gt
  apply (div_lt_iff₀ (sq_pos_of_pos hlam)).mpr
  norm_num [kernelRelativeError]
  nlinarith [sieveLambda_gt]

/-- The dimension bound needed by the elementary kernel estimates. -/
theorem sieveDimension_ge_kernel_bound : 400000001 ≤ sieveDimension := by
  have hkpos : 0 < (sieveDimension : ℝ) := by exact_mod_cast sieveDimension_pos
  have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos (by norm_num : (0 : ℝ) < 40))
  rw [Real.log_div (ne_of_gt hkpos) (by norm_num)] at hlog
  change sieveLambda - Real.log 40 ≤ (sieveDimension : ℝ) / 40 - 1 at hlog
  have h40 := Real.log_le_self (show (0 : ℝ) ≤ 40 by norm_num)
  have hkreal : (400000001 : ℝ) ≤ (sieveDimension : ℝ) := by linarith [sieveLambda_gt]
  exact_mod_cast hkreal

/-- The rectangular upper-bound correction fits one quarter of `η`. -/
theorem kernel_rectangle_correction_lt : 10 / (sieveDimension : ℝ) < kernelRelativeError / 4 := by
  have hkreal : (400000001 : ℝ) ≤ (sieveDimension : ℝ) := by
    exact_mod_cast sieveDimension_ge_kernel_bound
  have hkpos : 0 < (sieveDimension : ℝ) := by linarith
  apply (div_lt_iff₀ hkpos).mpr
  rw [show kernelRelativeError / 4 = (1 : ℝ) / 40000000 by norm_num [kernelRelativeError]]
  linarith

/-- The two elementary losses together fit the stated `η = 10⁻⁷`. -/
theorem kernel_elementary_error_lt :
    324 / sieveLambda ^ 2 + 10 / (sieveDimension : ℝ) < kernelRelativeError / 2 := by
  linarith [kernel_rectangular_loss_lt, kernel_rectangle_correction_lt]

/-- The rectangular upper and lower comparisons fit the multiplicative kernel budget. -/
theorem kernel_rectangle_ratio_le :
    (1 + 10 / (sieveDimension : ℝ)) / (1 - 324 / sieveLambda ^ 2) ≤
      1 + kernelRelativeError := by
  have hloss := kernel_rectangular_loss_lt
  have hc := kernel_rectangle_correction_lt
  have hloss0 : 0 ≤ 324 / sieveLambda ^ 2 := by positivity
  have heq : kernelRelativeError = (1 : ℝ) / 10000000 := rfl
  rw [heq] at hloss hc ⊢
  apply (div_le_iff₀ (by linarith : 0 < 1 - 324 / sieveLambda ^ 2)).mpr
  nlinarith

theorem sieveKernelH_pos : 0 < sieveKernelH := by
  have hkpos : 0 < (sieveDimension : ℝ) := by exact_mod_cast sieveDimension_pos
  have hlam : 0 < sieveLambda := lt_trans (by norm_num) sieveLambda_gt
  unfold sieveKernelH sieveDelta
  positivity

/-- The one-dimensional derivative scale is below `k³`. -/
theorem sieveKernelH_inv_lt : sieveKernelH⁻¹ < (sieveDimension : ℝ) ^ 3 := by
  have hk : (400000001 : ℝ) ≤ (sieveDimension : ℝ) := by
    exact_mod_cast sieveDimension_ge_kernel_bound
  have hkpos : 0 < (sieveDimension : ℝ) := by linarith
  have hlog : sieveLambda < (sieveDimension : ℝ) :=
    (Real.log_le_sub_one_of_pos hkpos).trans_lt (by linarith)
  unfold sieveKernelH sieveDelta
  rw [inv_div]
  apply (div_lt_iff₀ (by norm_num : 0 < 9 * ((1 : ℝ) / 3200))).mpr
  calc
    10 * (sieveDimension : ℝ) * sieveLambda < 10 * (sieveDimension : ℝ) * sieveDimension :=
      mul_lt_mul_of_pos_left hlog (by positivity)
    _ < (sieveDimension : ℝ) ^ 3 * (9 * (1 / 3200)) := by
      have hcoef : 0 < (9 / 3200 : ℝ) * sieveDimension - 10 := by linarith
      nlinarith [mul_pos (sq_pos_of_pos hkpos) hcoef]

end

end Erdos287
