import Erdos287.KernelIntegrals.Physical

namespace Erdos287.KernelIntegrals

noncomputable section

theorem kernelScale_mass_ge_inv_sq {k : ℝ} (hk : 0 < k) (hl : 11040000 < Real.log k) :
    1 / k ^ 2 ≤ kernelScale k sieveDelta * mass k := by
  have hlog : Real.log k ≤ 2 * Real.sqrt k := by
    have h := Real.log_le_rpow_div hk.le (show (0 : ℝ) < 1 / 2 by norm_num)
    simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using h
  have hs : 5520000 < Real.sqrt k := by linarith
  have hs0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hnum : 32000 * Real.log k ≤ 9 * (k - 1) := by
    have hp := mul_nonneg hs0 (show 0 ≤ 9 * Real.sqrt k - 64001 by linarith)
    nlinarith
  have heq : kernelScale k sieveDelta * mass k = 9 * (k - 1) / (32000 * k ^ 2 * Real.log k) := by
    unfold kernelScale sieveDelta mass
    field_simp
    ring
  rw [heq]
  apply (div_le_div_iff₀ (sq_pos_of_pos hk) (by positivity : 0 < 32000 * k ^ 2 * Real.log k)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg k)]

theorem sieveKernelH_mass_ge_inv_sq :
    1 / (sieveDimension : ℝ) ^ 2 ≤ sieveKernelH * mass sieveDimension :=
  kernelScale_mass_ge_inv_sq (by exact_mod_cast sieveDimension_pos) sieveLambda_gt

theorem tensorMoment_lower_from_mass {k h : ℝ} {m n : ℕ} (hk : 1 < k) (hh : 0 < h)
    (hlog : mass k ≤ Real.log k) (hmass : 1 / k ^ 2 ≤ h * mass k) :
    1 / k ^ (2 * (n + 2 * m)) ≤ tensorMoment k h m n := by
  rw [tensorMoment_eq hk.le hh]
  have hp : (1 / k ^ 2) ^ (n + 2 * m) = 1 / k ^ (2 * (n + 2 * m)) := by
    rw [div_pow, one_pow, ← pow_mul]
  rw [← hp, pow_add]
  calc
    _ ≤ (h * mass k) ^ n * (h * mass k) ^ (2 * m) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hmass _) (pow_le_pow_left₀ (by positivity) hmass _)
        (by positivity) (by positivity [mass_pos hk])
    _ ≤ (h * mass k) ^ n * (h * Real.log k) ^ (2 * m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [mass_pos hk])
        (mul_le_mul_of_nonneg_left hlog hh.le) _) (by positivity [mass_pos hk])
    _ = _ := by ring

theorem inverse_power_absorption {k : ℝ} (hk : 2 ≤ k) {a b : ℕ} (hab : a + 1 ≤ b) :
    1 / k ^ b ≤ (1 / 2) * (1 / k ^ a) := by
  have hk0 : 0 < k := by linarith
  have hpow : 2 * k ^ a ≤ k ^ b := by
    calc
      _ ≤ k * k ^ a := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = k ^ (a + 1) := by rw [pow_succ]; ring
      _ ≤ k ^ b := pow_le_pow_right₀ (by linarith : 1 ≤ k) hab
  apply (div_le_iff₀ (pow_pos hk0 _)).mpr
  have hp : (k ^ a)⁻¹ * k ^ a = 1 := inv_mul_cancel₀ (ne_of_gt (pow_pos hk0 a))
  have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (k ^ a)⁻¹ by positivity)
  simp only [one_div]
  nlinarith [hp]

theorem sieve_retained_fraction_ge_half : (1 : ℝ) / 2 ≤ 1 - 324 / sieveLambda ^ 2 := by
  have h := kernel_rectangular_loss_lt
  norm_num [kernelRelativeError] at h
  linarith

theorem sieve_moment_lower_bound {m n : ℕ} (hm : m ≤ 2) (hmn : m + n = sieveDimension) :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤
      scaledSmoothMoment sieveDimension sieveDelta m n := by
  have hk : (2 : ℝ) ≤ sieveDimension := by exact_mod_cast (show 2 ≤ sieveDimension by have := sieveDimension_ge_26; omega)
  have hmass : mass (sieveDimension : ℝ) ≤ Real.log sieveDimension := by
    have hm1 : mass (sieveDimension : ℝ) ≤ 1 := by
      unfold mass
      have : (0 : ℝ) ≤ 1 / (sieveDimension : ℝ) := by positivity
      linarith
    change mass (sieveDimension : ℝ) ≤ sieveLambda
    linarith [sieveLambda_gt]
  have hcore := tensorMoment_lower_from_mass (m := m) (n := n) (by linarith : (1 : ℝ) < sieveDimension)
    sieveKernelH_pos hmass sieveKernelH_mass_ge_inv_sq
  calc
    _ ≤ (1 / 2) * (1 / (sieveDimension : ℝ) ^ (2 * (n + 2 * m))) := by
      apply inverse_power_absorption hk
      have := sieveDimension_ge_26
      omega
    _ ≤ (1 / 2) * tensorMoment sieveDimension sieveKernelH m n :=
      mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ ≤ (1 - 324 / sieveLambda ^ 2) * tensorMoment sieveDimension sieveKernelH m n :=
      mul_le_mul_of_nonneg_right sieve_retained_fraction_ge_half (by
        rw [tensorMoment_eq (by linarith : (1 : ℝ) ≤ sieveDimension) sieveKernelH_pos]
        exact mul_nonneg (pow_nonneg (by
          exact mul_nonneg sieveKernelH_pos.le
            (Real.log_pos (show (1 : ℝ) < sieveDimension by linarith)).le) _) (pow_nonneg (by
            exact mul_nonneg sieveKernelH_pos.le (mass_pos (show (1 : ℝ) < sieveDimension by linarith)).le) _))
    _ ≤ _ := (sieve_moment_bounds hm hmn.le).1

theorem sieveSmoothI_lower_bound :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ sieveSmoothI :=
  sieve_moment_lower_bound (by omega) (by omega)

theorem sieveSmoothJ_lower_bound :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ sieveSmoothJ := by
  apply sieve_moment_lower_bound (by omega)
  have := sieveDimension_ge_26
  omega

theorem sieveSmoothL_lower_bound :
    1 / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ sieveSmoothL := by
  apply sieve_moment_lower_bound (by omega)
  have := sieveDimension_ge_26
  omega

end

end Erdos287.KernelIntegrals
