import Erdos287.RootDistributionReduction.PlaneFourierWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

theorem norm_scalar_linear_derivative (g : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (z : ℂ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ g) z‖ ≤ ‖iteratedDeriv j f (g z)‖ * ‖g‖ ^ j := by
  rw [g.iteratedFDeriv_comp_right hf z (by simp : (j : ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [prod_const, card_univ, Fintype.card_fin]

theorem plane_derivative_product_bound {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (z : ℂ)
    (hc : ∀ i ≤ 10, ‖iteratedFDeriv ℝ i f z‖ ≤ C)
    (hd : ∀ i ≤ 10, ‖iteratedFDeriv ℝ i g z‖ ≤ D) {j : ℕ} (hj : j ≤ 10) :
    ‖iteratedFDeriv ℝ j (fun w ↦ f w * g w) z‖ ≤ 1024 * C * D := by
  apply (norm_iteratedFDeriv_mul_le hf hg z (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * C * D := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc i (hij.trans hj)) (Nat.cast_nonneg _))
        (hd (j - i) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (2 : ℝ) ^ j * C * D := by
      rw [← sum_mul, ← sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by
      have hp : (2 : ℝ) ^ j ≤ 1024 := by
        convert pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj using 1 <;> norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hC) hD

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem fixed_plane_derivative_constant_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 256 ≤ N ^ DITail.omega := by
  apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hN)
  rw [Real.log_pow]
  have hv := log_scale_lower_M26 hN
  have hl := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)
  norm_num only [Nat.cast_ofNat, DITail.omega]
  nlinarith only [hv, hl]

theorem poissonPlaneProfile_derivative_bound_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (ha : |a| ≤ N ^ (2 * DITail.omega))
    {z : ℂ} (hz : ‖z‖ ≤ 6) {j : ℕ} (hj : j ≤ 10) :
    ‖iteratedFDeriv ℝ j (poissonPlaneProfile DICutoff.order a) z‖ ≤ N ^ (34 * DITail.omega) := by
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
  have hellz : ell z ≤ 10 := by
    have hr := Complex.abs_re_le_norm z
    have hi := Complex.abs_im_le_norm z
    change z.re + (1 / 2 : ℝ) * z.im ≤ 10
    linarith [le_abs_self z.re, le_abs_self z.im]
  have hexp : Real.exp (ell z) ≤ N ^ DITail.omega := by
    apply (Real.exp_le_exp.mpr hellz).trans
    have he : Real.exp (10 : ℝ) ≤ 3 ^ (10 : ℕ) := by
      have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 10
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh ⊢
      exact hh
    exact he.trans ((by norm_num : (3 : ℝ) ^ (10 : ℕ) ≤ 10 ^ 256).trans hlarge)
  have harg : |a * Real.exp (ell z)| ≤ N ^ (3 * DITail.omega) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul ha hexp (Real.exp_nonneg _) (by positivity)).trans_eq
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hT : 1 ≤ N ^ (3 * DITail.omega) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega])
  let P : ℝ → ℂ := fun u ↦ DICutoff.schwartzPhi DICutoff.order (u + 2)
  let H : ℝ → ℂ := fun u ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp u)
  have hP : ContDiff ℝ ∞ P := ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp (contDiff_id.add contDiff_const)
  have hH : ContDiff ℝ ∞ H := ((𝓕 (DICutoff.schwartzPhi DICutoff.order)).smooth ⊤).comp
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
      ‖iteratedFDeriv ℝ i (H ∘ ell) z‖ ≤ N ^ (31 * DITail.omega) := by
    apply (norm_scalar_linear_derivative ell hH z i).trans
    have hfac : (i.factorial : ℝ) ≤ 3628800 := by
      have hf := Nat.factorial_le hi
      norm_num only [Nat.factorial] at hf
      exact_mod_cast hf
    have hh := cutoffFourier_log_derivative_bound DICutoff.order i a (ell z)
      (N ^ (3 * DITail.omega)) (by positivity) harg
    have hpow : (1 + N ^ (3 * DITail.omega)) ^ i ≤ (2 * N ^ (3 * DITail.omega)) ^ (10 : ℕ) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi)
    have h40 : (40 : ℝ) ^ i ≤ 40 ^ (10 : ℕ) := pow_le_pow_right₀ (by norm_num) hi
    have hellpow : ‖ell‖ ^ i ≤ (2 : ℝ) ^ (10 : ℕ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hell i).trans (pow_le_pow_right₀ (by norm_num) hi)
    have hh' : ‖iteratedDeriv i H (ell z)‖ ≤
        (3628800 : ℝ) * (5 * 40 ^ (10 : ℕ)) * (2 * N ^ (3 * DITail.omega)) ^ (10 : ℕ) := by
      apply hh.trans
      gcongr
    calc
      _ ≤ (3628800 : ℝ) * (5 * 40 ^ (10 : ℕ)) * (2 * N ^ (3 * DITail.omega)) ^ (10 : ℕ) * 2 ^ (10 : ℕ) :=
        mul_le_mul hh' hellpow (by positivity) (by positivity)
      _ ≤ N ^ DITail.omega * (N ^ (3 * DITail.omega)) ^ (10 : ℕ) := by
        have hc : (3628800 : ℝ) * (5 * 40 ^ (10 : ℕ)) * 2 ^ (10 : ℕ) * 2 ^ (10 : ℕ) ≤ N ^ DITail.omega :=
          (by norm_num : (3628800 : ℝ) * (5 * 40 ^ (10 : ℕ)) * 2 ^ (10 : ℕ) * 2 ^ (10 : ℕ) ≤ 10 ^ 256).trans hlarge
        rw [mul_pow]
        have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (N ^ (3 * DITail.omega)) ^ (10 : ℕ) by positivity)
        nlinarith only [hm]
      _ = _ := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]; congr 1; ring
  have hPP (i : ℕ) (hi : i ≤ 10) :
      ‖iteratedFDeriv ℝ i (fun w ↦ (P ∘ Complex.reCLM) w * (P ∘ Complex.imCLM) w) z‖ ≤
        1024 * N ^ DITail.omega * N ^ DITail.omega :=
    plane_derivative_product_bound (hP.comp Complex.reCLM.contDiff) (hP.comp Complex.imCLM.contDiff)
      (by positivity) (by positivity) z (hPn _ hre) (hPn _ him) hi
  have hh := plane_derivative_product_bound
    ((hP.comp Complex.reCLM.contDiff).mul (hP.comp Complex.imCLM.contDiff)) (hH.comp ell.contDiff)
    (by positivity) (by positivity) z hPP hHn hj
  have heq : poissonPlaneProfile DICutoff.order a =
      (fun w ↦ ((P ∘ Complex.reCLM) w * (P ∘ Complex.imCLM) w) * (H ∘ ell) w) := by
    funext w
    dsimp only [poissonPlaneProfile, Function.comp_apply, P, H, ell,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [show w.re + w.im / 2 = w.re + (1 / 2 : ℝ) * w.im by ring]
  rw [heq]
  apply hh.trans
  have hc : (1048576 : ℝ) ≤ N ^ DITail.omega := (by norm_num : (1048576 : ℝ) ≤ 10 ^ 256).trans hlarge
  calc
    _ = 1048576 * N ^ (33 * DITail.omega) := by
      rw [show 33 * DITail.omega = DITail.omega + DITail.omega + 31 * DITail.omega by ring,
        Real.rpow_add hN0, Real.rpow_add hN0]
      ring
    _ ≤ N ^ DITail.omega * N ^ (33 * DITail.omega) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
