import Erdos287.ClassicalDI.KernelData.Bounds
import Erdos287.KernelIntegrals.LowerBounds

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

open KernelIntegrals

attribute [local irreducible] sieveDimension M0

theorem kernelScale_mass_ge_inv_sq {k : ℝ} (hk : 0 < k) (hl : 276000000000 < Real.log k) :
    1 / k ^ 2 ≤ kernelScale k δ * KernelIntegrals.mass k := by
  have hlog : Real.log k ≤ 2 * Real.sqrt k := by
    have h := Real.log_le_rpow_div hk.le (show (0 : ℝ) < 1 / 2 by norm_num)
    simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using h
  have hs : 138000000000 < Real.sqrt k := by linarith
  have hs0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hnum : 10000000 * Real.log k ≤ 9 * (k - 1) := by
    have hp := mul_nonneg hs0 (show 0 ≤ 9 * Real.sqrt k - 20000001 by linarith)
    nlinarith
  have heq : kernelScale k δ * KernelIntegrals.mass k = 9 * (k - 1) / (10000000 * k ^ 2 * Real.log k) := by
    unfold kernelScale δ KernelIntegrals.mass
    field_simp
    ring
  rw [heq]
  apply (div_le_div_iff₀ (sq_pos_of_pos hk) (by positivity : 0 < 10000000 * k ^ 2 * Real.log k)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg k)]

theorem kernelH_mass_ge_inv_sq :
    1 / (sieveDimension : ℝ) ^ 2 ≤ kernelH * KernelIntegrals.mass sieveDimension :=
  (by
    change 1 / (sieveDimension : ℝ) ^ 2 ≤ kernelScale sieveDimension δ * KernelIntegrals.mass sieveDimension
    exact kernelScale_mass_ge_inv_sq (by exact_mod_cast sieveDimension_pos) kernelLambda_gt)

theorem sieve_retained_fraction_ge_half : (1 : ℝ) / 2 ≤ 1 - 324 / kernelLambda ^ 2 := by
  have h := kernel_rectangular_loss_lt
  norm_num [momentEta] at h
  linarith

theorem sieve_moment_lower_bound {m n : ℕ} (hm : m ≤ 2) (hmn : m + n = sieveDimension) :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤
      Integrals.scaledSmoothMoment sieveDimension δ m n := by
  have hk : (2 : ℝ) ≤ sieveDimension := by exact_mod_cast (show 2 ≤ sieveDimension by have := sieveDimension_ge_145; omega)
  have hmass : KernelIntegrals.mass (sieveDimension : ℝ) ≤ Real.log sieveDimension := by
    have hm1 : KernelIntegrals.mass (sieveDimension : ℝ) ≤ 1 := by
      unfold KernelIntegrals.mass
      have : (0 : ℝ) ≤ 1 / (sieveDimension : ℝ) := by positivity
      linarith
    change KernelIntegrals.mass (sieveDimension : ℝ) ≤ kernelLambda
    linarith [kernelLambda_gt]
  have hcore := tensorMoment_lower_from_mass (m := m) (n := n) (by linarith : (1 : ℝ) < sieveDimension)
    kernelH_pos hmass kernelH_mass_ge_inv_sq
  calc
    _ ≤ (1 / 2) * (1 / (sieveDimension : ℝ) ^ (2 * (n + 2 * m))) := by
      apply inverse_power_absorption hk
      have := sieveDimension_ge_145
      omega
    _ ≤ (1 / 2) * tensorMoment sieveDimension kernelH m n :=
      mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ ≤ (1 - 324 / kernelLambda ^ 2) * tensorMoment sieveDimension kernelH m n :=
      mul_le_mul_of_nonneg_right sieve_retained_fraction_ge_half (by
        rw [tensorMoment_eq (by linarith : (1 : ℝ) ≤ sieveDimension) kernelH_pos]
        exact mul_nonneg (pow_nonneg (by
          exact mul_nonneg kernelH_pos.le
            (Real.log_pos (show (1 : ℝ) < sieveDimension by linarith)).le) _) (pow_nonneg (by
            exact mul_nonneg kernelH_pos.le (mass_pos (show (1 : ℝ) < sieveDimension by linarith)).le) _))
    _ ≤ _ := (sieve_moment_bounds hm hmn.le).1

theorem smoothI_lower_bound :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ smoothI :=
  sieve_moment_lower_bound (by omega) (by omega)

theorem smoothJ_lower_bound :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ smoothJ := by
  apply sieve_moment_lower_bound (by omega)
  have := sieveDimension_ge_145
  omega

theorem smoothL_lower_bound :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ smoothL := by
  apply sieve_moment_lower_bound (by omega)
  have := sieveDimension_ge_145
  omega

end

end Erdos287.ClassicalDI.KernelData
