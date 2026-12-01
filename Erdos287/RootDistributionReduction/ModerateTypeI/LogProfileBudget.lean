import Erdos287.RootDistributionReduction.ModerateTypeI.LogProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform

private theorem iteratedDeriv_ofReal_profile {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

theorem typeILogWindow_log_length_le {L R : ℝ} (hL : 0 < L) (hR0 : 0 < R) (hR : R ≤ 4 * L) :
    Real.log R - Real.log L ≤ 2 := by
  have hl := Real.log_le_log hR0 hR
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hL.ne'] at hl
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith only [hl, h2, he]

theorem typeILogWindowSchwartz_derivative_l1_le (r j : ℕ) {w L R C : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hC : 0 ≤ C) (hbound : ∀ s, ‖iteratedDeriv j (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) s‖ ≤ C) :
    (∫ s : ℝ, ‖iteratedDeriv j (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) s‖) ≤ 2 * C := by
  have hz : ∀ s : ℝ, s ∉ Icc (Real.log L) (Real.log R) →
      ‖iteratedDeriv j (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) s‖ = 0 := by
    intro s hs
    rw [typeILogWindowSchwartz_derivative_zero_outside r j hw hL hR hs, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _s in Icc (Real.log L) (Real.log R), C := by
      apply setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro s hs
      exact hbound s
    _ = (Real.log R - Real.log L) * C := by simp [Real.log_le_log hL hLR]
    _ ≤ _ := mul_le_mul_of_nonneg_right (typeILogWindow_log_length_le hL hR hratio) hC

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILogWindowSchwartz_derivative_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hRY : R ≤ 2 * Y) (j : ℕ) (hj : j ≤ 30) (s : ℝ) :
    ‖iteratedDeriv j (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR : ℝ → ℂ) s‖ ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
  change ‖iteratedDeriv j (fun x ↦ (typeILogWindow DICutoff.order (typeILongWidth N Y) L R x : ℂ)) s‖ ≤ _
  rw [iteratedDeriv_ofReal_profile (typeILogWindow_contDiff _ _ _ _)]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact typeILongCutoff_log_derivative_M26 hN Y hY j hj L R s hRY

theorem typeILogWindowSchwartz_derivative_l1_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) (j : ℕ) (hj : j ≤ 30) :
    (∫ s : ℝ, ‖iteratedDeriv j (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR : ℝ → ℂ) s‖) ≤
      2 * N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  exact typeILogWindowSchwartz_derivative_l1_le _ j _ hL hR hLR hratio (by positivity)
    (typeILogWindowSchwartz_derivative_M26 hN Y hY hL hR hRY j hj)

theorem typeILogWindowSchwartz_fourier_le_two (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L) (t : ℝ) :
    ‖(𝓕 (typeILogWindowSchwartz r hw hL hR)) t‖ ≤ 2 := by
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  have hd (s : ℝ) : ‖iteratedDeriv 0 (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) s‖ ≤ 1 := by
    simp only [iteratedDeriv_zero, typeILogWindowSchwartz_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (typeILongCutoff_bounds r w L R (Real.exp s)).1]
    exact (typeILongCutoff_bounds r w L R (Real.exp s)).2
  simpa only [iteratedDeriv_zero, mul_one] using
    typeILogWindowSchwartz_derivative_l1_le r 0 hw hL hR hLR hratio (by norm_num : (0 : ℝ) ≤ 1) hd

theorem typeILogWindowSchwartz_fourier_weighted_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) (j : ℕ) (hj : j ≤ 30) (t : ℝ) :
    |t| ^ j * ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)) t‖ ≤
      2 * N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) :=
  (schwartz_fourier_weighted_bound _ j t).trans
    (typeILogWindowSchwartz_derivative_l1_M26 hN Y hY hL hR hLR hratio hRY j hj)

end

end Erdos287.PairPrimeMoment
