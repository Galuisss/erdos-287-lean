import Erdos287.RootDistributionReduction.EulerPhysicalBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff

theorem iteratedDeriv_tsupport_subset (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

def cutoffEulerBudget (r : ℕ) : ℝ := 5 * (320 * (r + 1 : ℝ)) ^ (12 : ℕ)

theorem cutoffEuler_derivative_support (r j n : ℕ) :
    tsupport (iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ)) ⊆
      Icc (0 : ℝ) 5 := by
  apply (iteratedDeriv_tsupport_subset _ n).trans
  apply (schwartzEuler_iterate_tsupport _ j).trans
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hn : DICutoff.phi r x ≠ 0 := by
    intro hz
    exact hx (by simp only [DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hh := DICutoff.support_phi_subset r hn
  exact ⟨by linarith [hh.1], hh.2⟩

theorem cutoffEuler_derivative_integrable (r j n : ℕ) :
    Integrable (iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ)) := by
  have hs : HasCompactSupport (iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (cutoffEuler_derivative_support r j n)
  exact ((((schwartzEuler^[j]) (DICutoff.schwartzPhi r)).smooth ⊤).continuous_iteratedDeriv n
    (by simp)).integrable_of_hasCompactSupport hs

theorem cutoffEuler_derivative_l1_bound (r : ℕ) (hr : 12 ≤ r + 1)
    (j n : ℕ) (hj : j ≤ 10) (hn : n ≤ 2) :
    (∫ x : ℝ, ‖iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ) x‖) ≤
      cutoffEulerBudget r := by
  let K : ℝ := 16 * (r + 1 : ℝ)
  have hK : 1 ≤ K := by dsimp [K]; norm_cast; omega
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ) x‖ ≤
        (320 * (r + 1 : ℝ)) ^ (12 : ℕ) := by
    have hh := schwartzEuler_iterate_derivative_bound (DICutoff.schwartzPhi r) hK (r + 1) x
      (by rw [abs_of_nonneg hx.1]; exact hx.2)
      (fun i hi ↦ DICutoff.schwartzPhi_derivative_bound r i hi x) j n (by omega)
    apply hh.trans
    calc
      _ ≤ (20 : ℝ) ^ (12 : ℕ) * K ^ (12 : ℕ) := by
        apply mul_le_mul
        · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((n + j + 6 : ℕ) : ℝ) ≤ 20 by exact_mod_cast (show n + j + 6 ≤ 20 by omega)) j).trans
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 20) (by omega)
        · exact pow_le_pow_right₀ hK (by omega)
        · positivity
        · positivity
      _ = _ := by rw [← mul_pow]; congr 1; dsimp [K]; ring
  have hzero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ) x‖ = 0 := by
    have hz : iteratedDeriv n ((schwartzEuler^[j]) (DICutoff.schwartzPhi r) : ℝ → ℂ) x = 0 := by
      by_contra hz
      exact hx (cutoffEuler_derivative_support r j n (subset_tsupport _ hz))
    rw [hz, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 5, (320 * (r + 1 : ℝ)) ^ (12 : ℕ) :=
      setIntegral_mono_on (cutoffEuler_derivative_integrable r j n).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpoint
    _ = _ := by simp [cutoffEulerBudget]

theorem cutoffEuler_fourier_weighted (r : ℕ) (hr : 12 ≤ r + 1) (j : ℕ) (hj : j ≤ 10) (t : ℝ) :
    |t| ^ 2 * ‖𝓕 ((schwartzEuler^[j]) (DICutoff.schwartzPhi r)) t‖ ≤ cutoffEulerBudget r := by
  let f := (schwartzEuler^[j]) (DICutoff.schwartzPhi r)
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he : (2 * Real.pi * |t|) ^ 2 * ‖𝓕 f t‖ =
      ‖𝓕 (iteratedDeriv 2 (f : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (f.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n _ ↦ cutoffEuler_derivative_integrable r j n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ 2 * ‖𝓕 f t‖ := by
      gcongr
      nlinarith [abs_nonneg t]
    _ = _ := he
    _ ≤ ∫ x : ℝ, ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ := Real.norm_fourier_le_integral_norm _ _
    _ ≤ _ := cutoffEuler_derivative_l1_bound r hr j 2 hj (by omega)

/-- The full logarithmic Fourier derivative has quadratic decay at every
frequency; the two physical integrations by parts retain the natural length gain. -/
theorem cutoffFourier_log_derivative_global (r : ℕ) (hr : 12 ≤ r + 1)
    (j : ℕ) (hj : j ≤ 10) (a u : ℝ) :
    (1 + |a * Real.exp u|) ^ 2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (DICutoff.schwartzPhi r) (a * Real.exp v)) u‖ ≤
        4 * cutoffEulerBudget r := by
  rw [schwartzEuler_log_fourier]
  have hn : ‖𝓕 ((schwartzEuler^[j]) (DICutoff.schwartzPhi r)) (a * Real.exp u)‖ ≤ cutoffEulerBudget r :=
    (Real.norm_fourier_le_integral_norm _ _).trans (cutoffEuler_derivative_l1_bound r hr j 0 hj (by omega))
  have hw := cutoffEuler_fourier_weighted r hr j hj (a * Real.exp u)
  have hm := mul_le_mul_of_nonneg_right (show (1 + |a * Real.exp u|) ^ 2 ≤
      2 * (1 + |a * Real.exp u| ^ 2) by nlinarith [sq_nonneg (|a * Real.exp u| - 1)])
    (norm_nonneg (𝓕 ((schwartzEuler^[j]) (DICutoff.schwartzPhi r)) (a * Real.exp u)))
  nlinarith only [hm, hn, hw]

end

end Erdos287.PairPrimeMoment
