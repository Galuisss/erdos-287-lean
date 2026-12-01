import Erdos287.DICutoff
import Mathlib.Analysis.Complex.RealDeriv

namespace Erdos287.DICutoff

noncomputable section
open MeasureTheory Set
open scoped ContDiff SchwartzMap FourierTransform

private theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

theorem schwartzPhi_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (t : ℝ) :
    ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) t‖ ≤ (16 * (r + 1 : ℝ)) ^ j := by
  change ‖iteratedDeriv j (fun x ↦ (phi r x : ℂ)) t‖ ≤ _
  rw [iteratedDeriv_ofReal (phi_contDiff r)]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using phi_derivative_bound r j hj t

theorem phi_derivative_zero_outside (r j : ℕ) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 5) :
    iteratedDeriv j (phi r) t = 0 := by
  have ht' : t ∉ tsupport (phi r) := by
    intro hh
    have hi := tsupport_phi_subset r hh
    exact ht ⟨by linarith [hi.1], hi.2⟩
  have hz : iteratedFDeriv ℝ j (phi r) t = 0 :=
    Function.notMem_support.mp (fun hh ↦ ht' (support_iteratedFDeriv_subset j hh))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

theorem schwartzPhi_derivative_integrable (r j : ℕ) :
    Integrable (iteratedDeriv j (schwartzPhi r : ℝ → ℂ)) := by
  apply ((schwartzPhi r).smooth ⊤ |>.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
  rw [iteratedDeriv_eq_equiv_comp]
  exact (((phi_hasCompactSupport r).comp_left Complex.ofReal_zero).iteratedFDeriv j).comp_left (map_zero _)

/-- The `L¹` derivative budget retains the support length five. -/
theorem schwartzPhi_derivative_l1_bound (r j : ℕ) (hj : j ≤ r + 1) :
    (∫ t, ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) t‖) ≤
      5 * (16 * (r + 1 : ℝ)) ^ j := by
  have hz : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 5 →
      ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) t‖ = 0 := by
    intro t ht
    change ‖iteratedDeriv j (fun x ↦ (phi r x : ℂ)) t‖ = 0
    rw [iteratedDeriv_ofReal (phi_contDiff r)]
    simp only [phi_derivative_zero_outside r j ht, Complex.ofReal_zero, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _t in Icc (0 : ℝ) 5, (16 * (r + 1 : ℝ)) ^ j := by
      apply setIntegral_mono_on (schwartzPhi_derivative_integrable r j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      exact fun t _ ↦ schwartzPhi_derivative_bound r j hj t
    _ = _ := by simp

/-- Repeated integration by parts for the actual DI cutoff. -/
theorem schwartzPhi_fourier_weighted_bound (r j : ℕ) (hj : j ≤ r + 1) (t : ℝ) :
    |t| ^ j * ‖𝓕 (schwartzPhi r) t‖ ≤ 5 * (16 * (r + 1 : ℝ)) ^ j := by
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hder : (2 * Real.pi * |t|) ^ j * ‖𝓕 (schwartzPhi r) t‖ =
      ‖𝓕 (iteratedDeriv j (schwartzPhi r : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv
      ((schwartzPhi r).smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n _ ↦ schwartzPhi_derivative_integrable r n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ j * ‖𝓕 (schwartzPhi r) t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith [abs_nonneg t]
    _ = _ := hder
    _ ≤ ∫ x, ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) x‖ :=
      Real.norm_fourier_le_integral_norm _ _
    _ ≤ _ := schwartzPhi_derivative_l1_bound r j hj

theorem schwartzPhi_fourier_decay (r j : ℕ) (hj : j ≤ r + 1) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (schwartzPhi r) t‖ ≤ 5 * (16 * (r + 1 : ℝ) / |t|) ^ j := by
  have htj : 0 < |t| ^ j := pow_pos (abs_pos.mpr ht) _
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ htj).mpr
  simpa only [mul_comm _ (|t| ^ j)] using schwartzPhi_fourier_weighted_bound r j hj t

end

end Erdos287.DICutoff
