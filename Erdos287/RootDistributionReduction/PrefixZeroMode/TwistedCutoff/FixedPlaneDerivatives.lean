import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedScale
import Erdos287.RootDistributionReduction.PoissonPlaneDerivatives
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Plane

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem fixed_twistedPoissonPlane_derivative {a : ℝ} (τ : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 6) {j : ℕ} (hj : j ≤ 10) :
    ‖iteratedFDeriv ℝ j (physicalPoissonPlaneProfile DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) z‖ ≤
      (fixedSourceConstant ^ (8 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hlarge : (10 : ℝ) ^ (256 : ℕ) ≤ fixedSourceConstant := by rfl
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
      ‖iteratedFDeriv ℝ i (P ∘ g) z‖ ≤ fixedSourceConstant := by
    apply (norm_scalar_linear_derivative g hP z i).trans
    have hd : ‖iteratedDeriv i P (g z)‖ ≤ fixedSourceConstant := by
      dsimp only [P]
      rw [iteratedDeriv_comp_add_const]
      apply (DICutoff.schwartzPhi_derivative_bound DICutoff.order i (hi.trans (by norm_num [DICutoff.order])) _).trans
      exact ((pow_le_pow_right₀ (by norm_num [DICutoff.order] : (1 : ℝ) ≤ 16 * (DICutoff.order + 1 : ℝ)) hi).trans
        (by norm_num [DICutoff.order] : (16 * (DICutoff.order + 1 : ℝ)) ^ (10 : ℕ) ≤ 10 ^ 256)).trans hlarge
    calc
      _ ≤ fixedSourceConstant * 1 := mul_le_mul hd (pow_le_one₀ (norm_nonneg _) hg)
        (by positivity [fixedSourceConstant_one_le]) (by positivity [fixedSourceConstant_one_le])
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
      ‖iteratedFDeriv ℝ i (H ∘ ell) z‖ ≤ (fixedSourceConstant ^ (4 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
    apply (norm_scalar_linear_derivative ell hH z i).trans
    have hh : ‖iteratedDeriv i H (ell z)‖ ≤ (fixedSourceConstant ^ (3 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 :=
      twistedPhiFourier_log_scale_fixed τ hi hellz
    have hellpow : ‖ell‖ ^ i ≤ (2 : ℝ) ^ (10 : ℕ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hell i).trans (pow_le_pow_right₀ (by norm_num) hi)
    have hc : (2 : ℝ) ^ (10 : ℕ) ≤ fixedSourceConstant :=
      (by norm_num : (2 : ℝ) ^ (10 : ℕ) ≤ 10 ^ 256).trans hlarge
    calc
      _ ≤ ((fixedSourceConstant ^ (3 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) * 2 ^ (10 : ℕ) :=
        mul_le_mul hh hellpow (by positivity [fixedSourceConstant_one_le]) (by positivity [fixedSourceConstant_one_le])
      _ ≤ ((fixedSourceConstant ^ (3 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2) * fixedSourceConstant :=
        mul_le_mul_of_nonneg_left hc (by positivity [fixedSourceConstant_one_le])
      _ = _ := by
        ring
  have hPP (i : ℕ) (hi : i ≤ 10) :
      ‖iteratedFDeriv ℝ i (fun w ↦ (P ∘ Complex.reCLM) w * (P ∘ Complex.imCLM) w) z‖ ≤
        1024 * fixedSourceConstant * fixedSourceConstant :=
    plane_derivative_product_bound (hP.comp Complex.reCLM.contDiff) (hP.comp Complex.imCLM.contDiff)
      (by positivity [fixedSourceConstant_one_le]) (by positivity [fixedSourceConstant_one_le]) z (hPn _ hre) (hPn _ him) hi
  have hh := plane_derivative_product_bound
    ((hP.comp Complex.reCLM.contDiff).mul (hP.comp Complex.imCLM.contDiff)) (hH.comp ell.contDiff)
    (by positivity [fixedSourceConstant_one_le]) (by positivity [fixedSourceConstant_one_le]) z hPP hHn hj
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
  have hc : (1048576 : ℝ) ≤ fixedSourceConstant :=
    (by norm_num : (1048576 : ℝ) ≤ 10 ^ 256).trans hlarge
  calc
    _ = (1048576 * fixedSourceConstant ^ (6 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
      ring
    _ ≤ (fixedSourceConstant * (fixedSourceConstant ^ (6 : ℕ) * (1 + |τ|) ^ (12 : ℕ))) / (1 + |a|) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc
        (show 0 ≤ fixedSourceConstant ^ (6 : ℕ) * (1 + |τ|) ^ (12 : ℕ) by positivity [fixedSourceConstant_one_le])
    _ = (fixedSourceConstant ^ (7 : ℕ) * (1 + |τ|) ^ (12 : ℕ)) / (1 + |a|) ^ 2 := by
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ fixedSourceConstant_one_le (by norm_num : (7 : ℕ) ≤ 8)) (by positivity [fixedSourceConstant_one_le]))
      (sq_nonneg _)

end

end Erdos287.PairPrimeMoment
