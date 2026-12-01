import Erdos287.KernelIntegrals.Corrections

namespace Erdos287.KernelIntegrals

noncomputable section

/-- The Jacobian in the coordinates `t = h y`: each retained coordinate gives
one factor of `h`, and each coordinate integrated before squaring gives two. -/
def scaledSmoothMoment (k : ℕ) (δ : ℝ) (m n : ℕ) : ℝ :=
  kernelScale k δ ^ (n + 2 * m) * smoothMoment k (kernelScale k δ) δ m n

theorem scaled_rectangle_identity {k : ℝ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) (m n : ℕ) :
    kernelScale k δ ^ (n + 2 * m) * (Real.log k ^ (2 * m) * mass k ^ n) =
      tensorMoment k (kernelScale k δ) m n := by
  rw [tensorMoment_eq hk.le (kernelScale_pos hk hδ)]
  simp only [pow_add, mul_pow]
  ring

theorem scaledSmoothMoment_bounds {k m n : ℕ} {δ : ℝ} (hk : 4 ≤ k) (hδ : 0 < δ)
    (hlog : 72 ≤ Real.log k) (hm : m ≤ 2) (hmn : m + n ≤ k) :
    (1 - 324 / (Real.log k) ^ 2) * tensorMoment k (kernelScale k δ) m n ≤
        scaledSmoothMoment k δ m n ∧
      scaledSmoothMoment k δ m n ≤
        (1 + 10 / (k : ℝ)) * tensorMoment k (kernelScale k δ) m n := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 1 < k := by omega
  have hk1R : (1 : ℝ) < k := by exact_mod_cast hk1
  have hh : 0 ≤ kernelScale k δ ^ (n + 2 * m) := by positivity [kernelScale_pos hk1R hδ]
  have hr := scaled_rectangle_identity hk1R hδ m n
  constructor
  · have hb := smoothMoment_lower hk1 hδ (by omega : n ≤ k)
      (smoothing_margin_le hk1R hδ hlog hm (by exact_mod_cast hmn))
    have H := mul_le_mul_of_nonneg_left hb hh
    unfold scaledSmoothMoment
    rw [← hr]
    convert H using 1
    ring
  · have hb := (smoothMoment_upper (k := k) (m := m) (n := n) (by omega) (kernelScale k δ) δ).trans
      (rectangular_moment_correction hkR (by linarith) hm (by exact_mod_cast (by omega : n ≤ k)))
    have H := mul_le_mul_of_nonneg_left hb hh
    unfold scaledSmoothMoment
    rw [← hr]
    convert H using 1
    ring

def sieveSmoothI : ℝ := scaledSmoothMoment sieveDimension sieveDelta 0 sieveDimension
def sieveSmoothJ : ℝ := scaledSmoothMoment sieveDimension sieveDelta 1 (sieveDimension - 1)
def sieveSmoothL : ℝ := scaledSmoothMoment sieveDimension sieveDelta 2 (sieveDimension - 2)

theorem sieve_moment_bounds {m n : ℕ} (hm : m ≤ 2) (hmn : m + n ≤ sieveDimension) :
    (1 - 324 / sieveLambda ^ 2) * tensorMoment sieveDimension sieveKernelH m n ≤
        scaledSmoothMoment sieveDimension sieveDelta m n ∧
      scaledSmoothMoment sieveDimension sieveDelta m n ≤
        (1 + 10 / (sieveDimension : ℝ)) * tensorMoment sieveDimension sieveKernelH m n := by
  apply scaledSmoothMoment_bounds
  · have := sieveDimension_ge_26; omega
  · norm_num [sieveDelta]
  · change 72 ≤ sieveLambda
    linarith [sieveLambda_gt]
  · exact hm
  · exact hmn

theorem sieveSmoothI_bounds :
    (1 - 324 / sieveLambda ^ 2) * rectangleI sieveDimension sieveKernelH ≤ sieveSmoothI ∧
      sieveSmoothI ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleI sieveDimension sieveKernelH :=
  sieve_moment_bounds (by omega) (by omega)

theorem sieveSmoothJ_bounds :
    (1 - 324 / sieveLambda ^ 2) * rectangleJ sieveDimension sieveKernelH ≤ sieveSmoothJ ∧
      sieveSmoothJ ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleJ sieveDimension sieveKernelH := by
  apply sieve_moment_bounds (by omega)
  have := sieveDimension_ge_26
  omega

theorem sieveSmoothL_bounds :
    (1 - 324 / sieveLambda ^ 2) * rectangleL sieveDimension sieveKernelH ≤ sieveSmoothL ∧
      sieveSmoothL ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleL sieveDimension sieveKernelH := by
  apply sieve_moment_bounds (by omega)
  have := sieveDimension_ge_26
  omega

theorem sieve_retained_fraction_pos : 0 < 1 - 324 / sieveLambda ^ 2 := by
  have h := kernel_rectangular_loss_lt
  norm_num [kernelRelativeError] at h
  linarith

theorem sieveSmoothI_pos : 0 < sieveSmoothI := by
  have hk : 1 < sieveDimension := by have := sieveDimension_ge_26; omega
  exact (mul_pos sieve_retained_fraction_pos (rectangleI_pos hk sieveKernelH_pos)).trans_le
    sieveSmoothI_bounds.1

theorem sieve_kernel_budget_upper :
    1 + 10 / (sieveDimension : ℝ) ≤ (1 + kernelRelativeError) * (1 - 324 / sieveLambda ^ 2) :=
  (div_le_iff₀ sieve_retained_fraction_pos).mp kernel_rectangle_ratio_le

theorem sieve_kernel_budget_lower :
    (1 - kernelRelativeError) * (1 + 10 / (sieveDimension : ℝ)) ≤
      1 - 324 / sieveLambda ^ 2 := by
  have h := mul_le_mul_of_nonneg_left sieve_kernel_budget_upper
    (show 0 ≤ 1 - kernelRelativeError by norm_num [kernelRelativeError])
  have ha := sieve_retained_fraction_pos
  change ((1 : ℝ) - 1 / 10000000) * (1 + 10 / (sieveDimension : ℝ)) ≤
    1 - 324 / sieveLambda ^ 2
  change ((1 : ℝ) - 1 / 10000000) * (1 + 10 / (sieveDimension : ℝ)) ≤
    ((1 : ℝ) - 1 / 10000000) * ((1 + 1 / 10000000) * (1 - 324 / sieveLambda ^ 2)) at h
  nlinarith

theorem sieveSmooth_J_ratio :
    (1 - kernelRelativeError) * sieveKernelT ≤
      (sieveDimension : ℝ) * sieveSmoothJ / sieveSmoothI := by
  have hk : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hkN : 1 < sieveDimension := by have := sieveDimension_ge_26; omega
  have hi0 := rectangleI_pos hkN sieveKernelH_pos
  have ht : 0 < sieveKernelT := lt_trans (by norm_num) sieveKernelT_gt
  have hr : sieveKernelT * rectangleI sieveDimension sieveKernelH =
      (sieveDimension : ℝ) * rectangleJ sieveDimension sieveKernelH :=
    ((div_eq_iff (ne_of_gt hi0)).mp sieve_rectangle_J_ratio).symm
  apply (le_div_iff₀ sieveSmoothI_pos).mpr
  calc
    _ ≤ (1 - kernelRelativeError) * sieveKernelT *
        ((1 + 10 / (sieveDimension : ℝ)) * rectangleI sieveDimension sieveKernelH) :=
      mul_le_mul_of_nonneg_left sieveSmoothI_bounds.2
        (mul_nonneg (by norm_num [kernelRelativeError]) ht.le)
    _ = ((1 - kernelRelativeError) * (1 + 10 / (sieveDimension : ℝ))) *
        (sieveKernelT * rectangleI sieveDimension sieveKernelH) := by ring
    _ ≤ (1 - 324 / sieveLambda ^ 2) * (sieveKernelT * rectangleI sieveDimension sieveKernelH) :=
      mul_le_mul_of_nonneg_right sieve_kernel_budget_lower (mul_pos ht hi0).le
    _ = (sieveDimension : ℝ) *
        ((1 - 324 / sieveLambda ^ 2) * rectangleJ sieveDimension sieveKernelH) := by rw [hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sieveSmoothJ_bounds.1 hk.le

theorem sieveSmooth_L_ratio :
    sieveSmoothL / sieveSmoothI ≤
      (1 + kernelRelativeError) * (sieveKernelT / (sieveDimension : ℝ)) ^ 2 := by
  have hkN : 1 < sieveDimension := by have := sieveDimension_ge_26; omega
  have hi0 := rectangleI_pos hkN sieveKernelH_pos
  have hr : rectangleL sieveDimension sieveKernelH =
      (sieveKernelT / (sieveDimension : ℝ)) ^ 2 * rectangleI sieveDimension sieveKernelH :=
    (div_eq_iff (ne_of_gt hi0)).mp sieve_rectangle_L_ratio
  apply (div_le_iff₀ sieveSmoothI_pos).mpr
  calc
    _ ≤ (1 + 10 / (sieveDimension : ℝ)) * rectangleL sieveDimension sieveKernelH :=
      sieveSmoothL_bounds.2
    _ = (1 + 10 / (sieveDimension : ℝ)) *
        ((sieveKernelT / (sieveDimension : ℝ)) ^ 2 * rectangleI sieveDimension sieveKernelH) := by rw [hr]
    _ ≤ ((1 + kernelRelativeError) * (1 - 324 / sieveLambda ^ 2)) *
        ((sieveKernelT / (sieveDimension : ℝ)) ^ 2 * rectangleI sieveDimension sieveKernelH) :=
      mul_le_mul_of_nonneg_right sieve_kernel_budget_upper
        (mul_nonneg (sq_nonneg _) hi0.le)
    _ = ((1 + kernelRelativeError) * (sieveKernelT / (sieveDimension : ℝ)) ^ 2) *
        ((1 - 324 / sieveLambda ^ 2) * rectangleI sieveDimension sieveKernelH) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sieveSmoothI_bounds.1
      (mul_nonneg (by norm_num [kernelRelativeError]) (sq_nonneg _))

end

end Erdos287.KernelIntegrals
