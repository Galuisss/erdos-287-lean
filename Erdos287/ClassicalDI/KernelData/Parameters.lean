import Erdos287.ClassicalDI.Parameters
import Erdos287.KernelIntegrals.Probability
import Mathlib.Tactic.Linarith

/-! Symbolic parameter bounds for the concrete 145-group sieve kernel. -/

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

attribute [local irreducible] sieveDimension M0

def kernelLambda : ℝ := Real.log sieveDimension

def kernelT : ℝ := (9 / 10) * δ * kernelLambda / (1 - 1 / (sieveDimension : ℝ))

def kernelH : ℝ := KernelIntegrals.kernelScale sieveDimension δ

theorem sieveDimension_cast : (sieveDimension : ℝ) = 145 * (2 : ℝ) ^ 400000000000 := by
  unfold sieveDimension groupCount
  rw [Nat.cast_mul, blockSize_eq, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]

theorem kernelLambda_eq : kernelLambda = Real.log 145 + 400000000000 * Real.log 2 := by
  unfold kernelLambda
  rw [sieveDimension_cast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num

theorem kernelLambda_gt : 276000000000 < kernelLambda := by
  have h2 : (69 : ℝ) / 100 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have h145 : 0 < Real.log 145 := Real.log_pos (by norm_num)
  rw [kernelLambda_eq]
  nlinarith

theorem kernelT_gt_248000 : 248000 < kernelT := by
  have hk : (145 : ℝ) ≤ (sieveDimension : ℝ) := by exact_mod_cast sieveDimension_ge_145
  have hkpos : 0 < (sieveDimension : ℝ) := by linarith
  have hfrac : 1 / (sieveDimension : ℝ) < 1 := (div_lt_one hkpos).mpr (by linarith)
  have hfracnonneg : 0 ≤ 1 / (sieveDimension : ℝ) := by positivity
  unfold kernelT δ
  apply (lt_div_iff₀ (by linarith : 0 < 1 - 1 / (sieveDimension : ℝ))).mpr
  nlinarith [kernelLambda_gt]

theorem kernelT_gt : 200000 < kernelT :=
  lt_trans (by norm_num) kernelT_gt_248000

/-- The discarded rectangular mass uses less than one quarter of the kernel error budget. -/
theorem kernel_rectangular_loss_lt : 324 / kernelLambda ^ 2 < momentEta / 4 := by
  have hlam : 0 < kernelLambda := lt_trans (by norm_num) kernelLambda_gt
  apply (div_lt_iff₀ (sq_pos_of_pos hlam)).mpr
  norm_num [momentEta]
  nlinarith [kernelLambda_gt]

/-- The dimension bound needed by the elementary kernel estimates. -/
theorem sieveDimension_ge_kernel_bound : 400000001 ≤ sieveDimension := by
  have hkpos : 0 < (sieveDimension : ℝ) := by exact_mod_cast sieveDimension_pos
  have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos (by norm_num : (0 : ℝ) < 40))
  rw [Real.log_div (ne_of_gt hkpos) (by norm_num)] at hlog
  change kernelLambda - Real.log 40 ≤ (sieveDimension : ℝ) / 40 - 1 at hlog
  have h40 := Real.log_le_self (show (0 : ℝ) ≤ 40 by norm_num)
  have hkreal : (400000001 : ℝ) ≤ (sieveDimension : ℝ) := by linarith [kernelLambda_gt]
  exact_mod_cast hkreal

/-- The rectangular upper-bound correction fits one quarter of `η`. -/
theorem kernel_rectangle_correction_lt : 10 / (sieveDimension : ℝ) < momentEta / 4 := by
  have hkreal : (400000001 : ℝ) ≤ (sieveDimension : ℝ) := by
    exact_mod_cast sieveDimension_ge_kernel_bound
  have hkpos : 0 < (sieveDimension : ℝ) := by linarith
  apply (div_lt_iff₀ hkpos).mpr
  rw [show momentEta / 4 = (1 : ℝ) / 40000000 by norm_num [momentEta]]
  linarith

/-- The two elementary losses together fit the stated `η = 10⁻⁷`. -/
theorem kernel_elementary_error_lt :
    324 / kernelLambda ^ 2 + 10 / (sieveDimension : ℝ) < momentEta / 2 := by
  linarith [kernel_rectangular_loss_lt, kernel_rectangle_correction_lt]

/-- The rectangular upper and lower comparisons fit the multiplicative kernel budget. -/
theorem kernel_rectangle_ratio_le :
    (1 + 10 / (sieveDimension : ℝ)) / (1 - 324 / kernelLambda ^ 2) ≤
      1 + momentEta := by
  have hloss := kernel_rectangular_loss_lt
  have hc := kernel_rectangle_correction_lt
  have hloss0 : 0 ≤ 324 / kernelLambda ^ 2 := by positivity
  have heq : momentEta = (1 : ℝ) / 10000000 := rfl
  rw [heq] at hloss hc ⊢
  apply (div_le_iff₀ (by linarith : 0 < 1 - 324 / kernelLambda ^ 2)).mpr
  nlinarith

theorem kernelH_pos : 0 < kernelH :=
  KernelIntegrals.kernelScale_pos
    (by exact_mod_cast (show 1 < sieveDimension from lt_of_lt_of_le (by decide) sieveDimension_ge_145))
    (by norm_num [δ])

/-- The one-dimensional derivative scale is below `k³`. -/
theorem kernelH_inv_lt : kernelH⁻¹ < (sieveDimension : ℝ) ^ 3 := by
  have hk : (400000001 : ℝ) ≤ (sieveDimension : ℝ) := by
    exact_mod_cast sieveDimension_ge_kernel_bound
  have hkpos : 0 < (sieveDimension : ℝ) := by linarith
  have hlog : kernelLambda < (sieveDimension : ℝ) :=
    (Real.log_le_sub_one_of_pos hkpos).trans_lt (by linarith)
  unfold kernelH KernelIntegrals.kernelScale δ
  rw [inv_div]
  apply (div_lt_iff₀ (by norm_num : 0 < 9 * ((1 : ℝ) / 1000000))).mpr
  calc
    10 * (sieveDimension : ℝ) * kernelLambda < 10 * (sieveDimension : ℝ) * sieveDimension :=
      mul_lt_mul_of_pos_left hlog (by positivity)
    _ < (sieveDimension : ℝ) ^ 3 * (9 * (1 / 1000000)) := by
      have hcoef : 0 < (9 / 1000000 : ℝ) * sieveDimension - 10 := by linarith
      nlinarith [mul_pos (sq_pos_of_pos hkpos) hcoef]

theorem kernelH_coefficient_budget :
    (sieveDimension : ℝ) * kernelH * Real.log (sieveDimension + 1) ≤ 1 := by
  have hk : (2 : ℝ) ≤ sieveDimension := by
    exact_mod_cast (show 2 ≤ sieveDimension from (by decide : 2 ≤ 145).trans sieveDimension_ge_145)
  have hkpos : (0 : ℝ) < sieveDimension := by linarith
  have hl : 0 < Real.log (sieveDimension : ℝ) := Real.log_pos (by linarith)
  have hlog : Real.log ((sieveDimension : ℝ) + 1) ≤ 2 * Real.log (sieveDimension : ℝ) := by
    calc
      _ ≤ Real.log (2 * (sieveDimension : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (sieveDimension : ℝ) :=
        Real.log_mul (by norm_num) hkpos.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk]
  calc
    _ ≤ (sieveDimension : ℝ) * kernelH * (2 * Real.log (sieveDimension : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity [kernelH_pos])
    _ = 9 * δ / 5 := by
      unfold kernelH KernelIntegrals.kernelScale
      field_simp
      <;> ring
    _ ≤ 1 := by norm_num [δ]


end

end Erdos287.ClassicalDI.KernelData
