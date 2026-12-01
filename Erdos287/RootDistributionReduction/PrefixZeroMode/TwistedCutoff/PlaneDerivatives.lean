import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Threshold
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Plane

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem twistedPoissonPlaneProfile_global_derivative_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 6) {j : ℕ} (hj : j ≤ 10) :
    ‖iteratedFDeriv ℝ j (physicalPoissonPlaneProfile DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) z‖ ≤
      (N ^ (34 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hlarge := fixed_plane_derivative_constant_M26 hN
  let ell : ℂ →L[ℝ] ℝ := Complex.reCLM + (1 / 2 : ℝ) • Complex.imCLM
  have hell : ‖ell‖ ≤ 2 := by
    apply ell.opNorm_le_bound (by norm_num)
    intro w
    change |w.re + (1 / 2 : ℝ) * w.im| ≤ 2 * ‖w‖
    have h₁ := Complex.abs_re_le_norm w
    have h₂ := Complex.abs_im_le_norm w
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    norm_num
    linarith only [h₁, h₂, norm_nonneg w]
  have hellz : -10 ≤ ell z := by
    have hr := Complex.abs_re_le_norm z
    have hi := Complex.abs_im_le_norm z
    change -10 ≤ z.re + (1 / 2 : ℝ) * z.im
    linarith [neg_abs_le z.re, neg_abs_le z.im]
  let P : ℝ → ℂ := fun u ↦ DICutoff.schwartzPhi DICutoff.order (u + 2)
  let H : ℝ → ℂ := fun u ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp u)
  have hP : ContDiff ℝ ∞ P := ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp (contDiff_id.add contDiff_const)
  have hH : ContDiff ℝ ∞ H := ((𝓕 (twistedSchwartzPhi DICutoff.order τ)).smooth ⊤).comp
    (contDiff_const.mul Real.contDiff_exp)
  have hPn (g : ℂ →L[ℝ] ℝ) (hg : ‖g‖ ≤ 1) (i : ℕ) (hi : i ≤ 10) :
      ‖iteratedFDeriv ℝ i (P ∘ g) z‖ ≤ N ^ DITail.omega := by
    apply (norm_scalar_linear_derivative g hP z i).trans
    have hd : ‖iteratedDeriv i P (g z)‖ ≤ N ^ DITail.omega := by
      dsimp only [P]
      rw [iteratedDeriv_comp_add_const]
      apply (DICutoff.schwartzPhi_derivative_bound DICutoff.order i (hi.trans (by norm_num [DICutoff.order])) _).trans
      exact ((pow_le_pow_right₀ (by norm_num [DICutoff.order] : (1 : ℝ) ≤ 16 * (DICutoff.order + 1 : ℝ)) hi).trans
        (by norm_num [DICutoff.order] : (16 * (DICutoff.order + 1 : ℝ)) ^ (10 : ℕ) ≤ 10 ^ 256)).trans hlarge
    calc
      _ ≤ N ^ DITail.omega * 1 := mul_le_mul hd (pow_le_one₀ (norm_nonneg _) hg)
        (by positivity) (by positivity)
      _ = _ := mul_one _
  have hre : ‖Complex.reCLM‖ ≤ 1 := by
    apply Complex.reCLM.opNorm_le_bound (by norm_num)
    intro w
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm w
  have him : ‖Complex.imCLM‖ ≤ 1 := by
    apply Complex.imCLM.opNorm_le_bound (by norm_num)
    intro w
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm w
  have hHn (i : ℕ) (hi : i ≤ 10) :
      ‖iteratedFDeriv ℝ i (H ∘ ell) z‖ ≤ (N ^ (4 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
    apply (norm_scalar_linear_derivative ell hH z i).trans
    have hh : ‖iteratedDeriv i H (ell z)‖ ≤ (N ^ (3 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 :=
      twistedPhiFourier_log_scale_decay_M26 hN τ hi hellz
    have hellpow : ‖ell‖ ^ i ≤ (2 : ℝ) ^ (10 : ℕ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hell i).trans (pow_le_pow_right₀ (by norm_num) hi)
    have hc : (2 : ℝ) ^ (10 : ℕ) ≤ N ^ DITail.omega :=
      (by norm_num : (2 : ℝ) ^ (10 : ℕ) ≤ 10 ^ 256).trans hlarge
    calc
      _ ≤ ((N ^ (3 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) * 2 ^ (10 : ℕ) :=
        mul_le_mul hh hellpow (by positivity) (by positivity)
      _ ≤ ((N ^ (3 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) * N ^ DITail.omega :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by
        rw [show 4 * DITail.omega = 3 * DITail.omega + DITail.omega by ring, Real.rpow_add hN0]
        ring
  have hPP (i : ℕ) (hi : i ≤ 10) :
      ‖iteratedFDeriv ℝ i (fun w ↦ (P ∘ Complex.reCLM) w * (P ∘ Complex.imCLM) w) z‖ ≤
        1024 * N ^ DITail.omega * N ^ DITail.omega :=
    plane_derivative_product_bound (hP.comp Complex.reCLM.contDiff) (hP.comp Complex.imCLM.contDiff)
      (by positivity) (by positivity) z (hPn _ hre) (hPn _ him) hi
  have hh := plane_derivative_product_bound
    ((hP.comp Complex.reCLM.contDiff).mul (hP.comp Complex.imCLM.contDiff)) (hH.comp ell.contDiff)
    (by positivity) (by positivity) z hPP hHn hj
  have heq : physicalPoissonPlaneProfile DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a =
      (fun w ↦ ((P ∘ Complex.reCLM) w * (P ∘ Complex.imCLM) w) * (H ∘ ell) w) := by
    funext w
    dsimp only [physicalPoissonPlaneProfile, Function.comp_apply, P, H, ell,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [show w.re + w.im / 2 = w.re + (1 / 2 : ℝ) * w.im by ring]
  rw [heq]
  apply hh.trans
  have hc : (1048576 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (1048576 : ℝ) ≤ 10 ^ 256).trans hlarge
  calc
    _ = (1048576 * N ^ (6 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
      rw [show 6 * DITail.omega = DITail.omega + DITail.omega + 4 * DITail.omega by ring,
        Real.rpow_add hN0, Real.rpow_add hN0]
      ring
    _ ≤ (N ^ DITail.omega * (N ^ (6 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ))) / (1 + |a|) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc
        (show 0 ≤ N ^ (6 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) by positivity)
    _ = (N ^ (7 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
      rw [show 7 * DITail.omega = DITail.omega + 6 * DITail.omega by ring, Real.rpow_add hN0]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
          (by norm_num [DITail.omega] : 7 * DITail.omega ≤ 34 * DITail.omega)) (by positivity))
      (sq_nonneg _)

end

end Erdos287.PairPrimeMoment
