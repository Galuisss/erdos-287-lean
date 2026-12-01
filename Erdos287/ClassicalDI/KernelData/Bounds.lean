import Erdos287.ClassicalDI.KernelData.Core

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

open KernelIntegrals

attribute [local irreducible] sieveDimension M0


theorem sieve_moment_bounds {m n : ℕ} (hm : m ≤ 2) (hmn : m + n ≤ sieveDimension) :
    (1 - 324 / kernelLambda ^ 2) * tensorMoment sieveDimension kernelH m n ≤
        Integrals.scaledSmoothMoment sieveDimension δ m n ∧
      Integrals.scaledSmoothMoment sieveDimension δ m n ≤
        (1 + 10 / (sieveDimension : ℝ)) * tensorMoment sieveDimension kernelH m n := by
  apply Integrals.scaledSmoothMoment_bounds
  · have := sieveDimension_ge_145; omega
  · norm_num [δ]
  · change 72 ≤ kernelLambda
    linarith [kernelLambda_gt]
  · exact hm
  · exact hmn

theorem smoothI_bounds :
    (1 - 324 / kernelLambda ^ 2) * rectangleI sieveDimension kernelH ≤ smoothI ∧
      smoothI ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleI sieveDimension kernelH :=
  sieve_moment_bounds (by omega) (by omega)

theorem smoothJ_bounds :
    (1 - 324 / kernelLambda ^ 2) * rectangleJ sieveDimension kernelH ≤ smoothJ ∧
      smoothJ ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleJ sieveDimension kernelH := by
  apply sieve_moment_bounds (by omega)
  have := sieveDimension_ge_145
  omega

theorem smoothL_bounds :
    (1 - 324 / kernelLambda ^ 2) * rectangleL sieveDimension kernelH ≤ smoothL ∧
      smoothL ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleL sieveDimension kernelH := by
  apply sieve_moment_bounds (by omega)
  have := sieveDimension_ge_145
  omega

theorem sieve_retained_fraction_pos : 0 < 1 - 324 / kernelLambda ^ 2 := by
  have h := kernel_rectangular_loss_lt
  norm_num [momentEta] at h
  linarith

theorem smoothI_pos : 0 < smoothI := by
  have hk : 1 < sieveDimension := by have := sieveDimension_ge_145; omega
  exact (mul_pos sieve_retained_fraction_pos (rectangleI_pos hk kernelH_pos)).trans_le
    smoothI_bounds.1

theorem sieve_kernel_budget_upper :
    1 + 10 / (sieveDimension : ℝ) ≤ (1 + momentEta) * (1 - 324 / kernelLambda ^ 2) :=
  (div_le_iff₀ sieve_retained_fraction_pos).mp kernel_rectangle_ratio_le

theorem sieve_kernel_budget_lower :
    (1 - momentEta) * (1 + 10 / (sieveDimension : ℝ)) ≤
      1 - 324 / kernelLambda ^ 2 := by
  have h := mul_le_mul_of_nonneg_left sieve_kernel_budget_upper
    (show 0 ≤ 1 - momentEta by norm_num [momentEta])
  have ha := sieve_retained_fraction_pos
  change ((1 : ℝ) - 1 / 10000000) * (1 + 10 / (sieveDimension : ℝ)) ≤
    1 - 324 / kernelLambda ^ 2
  change ((1 : ℝ) - 1 / 10000000) * (1 + 10 / (sieveDimension : ℝ)) ≤
    ((1 : ℝ) - 1 / 10000000) * ((1 + 1 / 10000000) * (1 - 324 / kernelLambda ^ 2)) at h
  nlinarith

theorem rectangle_J_ratio_specialized :
    (sieveDimension : ℝ) * rectangleJ sieveDimension kernelH /
      rectangleI sieveDimension kernelH = kernelT := by
  have hk : 1 < sieveDimension := by have := sieveDimension_ge_145; omega
  rw [mul_div_assoc, rectangle_J_ratio hk kernelH_pos]
  change (sieveDimension : ℝ) *
      (kernelScale sieveDimension δ * (Real.log sieveDimension) ^ 2 /
        mass sieveDimension) = kernelT
  rw [scaled_rectangle_ratio (by exact_mod_cast hk)]
  change (sieveDimension : ℝ) * (kernelT / (sieveDimension : ℝ)) = kernelT
  exact mul_div_cancel₀ _ (ne_of_gt (by exact_mod_cast sieveDimension_pos : (0 : ℝ) < sieveDimension))

theorem rectangle_L_ratio_specialized :
    rectangleL sieveDimension kernelH / rectangleI sieveDimension kernelH =
      (kernelT / (sieveDimension : ℝ)) ^ 2 := by
  have hk : 2 ≤ sieveDimension := by have := sieveDimension_ge_145; omega
  rw [rectangle_L_ratio hk kernelH_pos]
  congr 1
  exact scaled_rectangle_ratio (by exact_mod_cast (by omega : 1 < sieveDimension))

theorem sieveSmooth_J_ratio :
    (1 - momentEta) * kernelT ≤
      (sieveDimension : ℝ) * smoothJ / smoothI := by
  have hk : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hkN : 1 < sieveDimension := by have := sieveDimension_ge_145; omega
  have hi0 := rectangleI_pos hkN kernelH_pos
  have ht : 0 < kernelT := lt_trans (by norm_num) kernelT_gt
  have hr : kernelT * rectangleI sieveDimension kernelH =
      (sieveDimension : ℝ) * rectangleJ sieveDimension kernelH :=
    ((div_eq_iff (ne_of_gt hi0)).mp rectangle_J_ratio_specialized).symm
  apply (le_div_iff₀ smoothI_pos).mpr
  calc
    _ ≤ (1 - momentEta) * kernelT *
        ((1 + 10 / (sieveDimension : ℝ)) * rectangleI sieveDimension kernelH) :=
      mul_le_mul_of_nonneg_left smoothI_bounds.2
        (mul_nonneg (by norm_num [momentEta]) ht.le)
    _ = ((1 - momentEta) * (1 + 10 / (sieveDimension : ℝ))) *
        (kernelT * rectangleI sieveDimension kernelH) := by ring
    _ ≤ (1 - 324 / kernelLambda ^ 2) * (kernelT * rectangleI sieveDimension kernelH) :=
      mul_le_mul_of_nonneg_right sieve_kernel_budget_lower (mul_pos ht hi0).le
    _ = (sieveDimension : ℝ) *
        ((1 - 324 / kernelLambda ^ 2) * rectangleJ sieveDimension kernelH) := by rw [hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left smoothJ_bounds.1 hk.le

theorem sieveSmooth_L_ratio :
    smoothL / smoothI ≤
      (1 + momentEta) * (kernelT / (sieveDimension : ℝ)) ^ 2 := by
  have hkN : 1 < sieveDimension := by have := sieveDimension_ge_145; omega
  have hi0 := rectangleI_pos hkN kernelH_pos
  have hr : rectangleL sieveDimension kernelH =
      (kernelT / (sieveDimension : ℝ)) ^ 2 * rectangleI sieveDimension kernelH :=
    (div_eq_iff (ne_of_gt hi0)).mp rectangle_L_ratio_specialized
  apply (div_le_iff₀ smoothI_pos).mpr
  calc
    _ ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleL sieveDimension kernelH :=
      smoothL_bounds.2
    _ = (1 + 10 / (sieveDimension : ℝ)) *
        ((kernelT / (sieveDimension : ℝ)) ^ 2 * rectangleI sieveDimension kernelH) := by rw [hr]
    _ ≤ ((1 + momentEta) * (1 - 324 / kernelLambda ^ 2)) *
        ((kernelT / (sieveDimension : ℝ)) ^ 2 * rectangleI sieveDimension kernelH) :=
      mul_le_mul_of_nonneg_right sieve_kernel_budget_upper
        (mul_nonneg (sq_nonneg _) hi0.le)
    _ = ((1 + momentEta) * (kernelT / (sieveDimension : ℝ)) ^ 2) *
        ((1 - 324 / kernelLambda ^ 2) * rectangleI sieveDimension kernelH) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left smoothI_bounds.1
      (mul_nonneg (by norm_num [momentEta]) (sq_nonneg _))

end

end Erdos287.ClassicalDI.KernelData
