import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform

def twistedCutoffEulerBudget (r : ℕ) (τ : ℝ) : ℝ :=
  5 * (800 * (r + 1 : ℝ) * (1 + |τ|)) ^ (12 : ℕ)

theorem twistedEuler_derivative_support (r : ℕ) (τ : ℝ) (j n : ℕ) :
    tsupport (iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ)) ⊆
      Icc (1 / 2 : ℝ) 5 :=
  (iteratedDeriv_tsupport_subset _ n).trans
    ((schwartzEuler_iterate_tsupport _ j).trans (twistedSchwartzPhi_tsupport r τ))

theorem twistedEuler_derivative_integrable (r : ℕ) (τ : ℝ) (j n : ℕ) :
    Integrable (iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ)) := by
  have hs : HasCompactSupport (iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (twistedEuler_derivative_support r τ j n)
  exact ((((schwartzEuler^[j]) (twistedSchwartzPhi r τ)).smooth ⊤).continuous_iteratedDeriv n
    (by simp)).integrable_of_hasCompactSupport hs

theorem twistedEuler_derivative_l1_bound (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (j n : ℕ) (hj : j ≤ 10) (hn : n ≤ 2) :
    (∫ x : ℝ, ‖iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖) ≤
      twistedCutoffEulerBudget r τ := by
  let K : ℝ := 40 * (r + 1 : ℝ) * (1 + |τ|)
  have hK : 1 ≤ K := by
    have hr0 := Nat.cast_nonneg (α := ℝ) r
    have hτ0 := abs_nonneg τ
    dsimp only [K]
    nlinarith [mul_nonneg hr0 hτ0]
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖ ≤
        (800 * (r + 1 : ℝ) * (1 + |τ|)) ^ (12 : ℕ) := by
    have hf (i : ℕ) (hi : i ≤ 12) : ‖iteratedDeriv i (twistedSchwartzPhi r τ : ℝ → ℂ) x‖ ≤ K ^ i := by
      by_cases hl : (1 / 2 : ℝ) ≤ x
      · exact twistedSchwartzPhi_derivative_bound r hr τ i hi ⟨hl, hx.2⟩
      · have hz : iteratedDeriv i (twistedSchwartzPhi r τ : ℝ → ℂ) x = 0 := by
          by_contra hz
          exact hl ((twistedEuler_derivative_support r τ 0 i (subset_tsupport _ hz)).1)
        rw [hz, norm_zero]
        positivity
    have hh := schwartzEuler_iterate_derivative_bound (twistedSchwartzPhi r τ) hK 12 x
      (by rw [abs_of_nonneg hx.1]; exact hx.2) hf j n (by omega)
    apply hh.trans
    calc
      _ ≤ (20 : ℝ) ^ (12 : ℕ) * K ^ (12 : ℕ) := by
        apply mul_le_mul
        · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((n + j + 6 : ℕ) : ℝ) ≤ 20 by exact_mod_cast (show n + j + 6 ≤ 20 by omega)) j).trans
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 20) (by omega)
        · exact pow_le_pow_right₀ hK (by omega)
        · positivity
        · positivity
      _ = _ := by rw [← mul_pow]; congr 1; dsimp only [K]; ring
  have hzero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖ = 0 := by
    have hz : iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x = 0 := by
      by_contra hz
      have hh := twistedEuler_derivative_support r τ j n (subset_tsupport _ hz)
      exact hx ⟨by linarith [hh.1], hh.2⟩
    rw [hz, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 5, (800 * (r + 1 : ℝ) * (1 + |τ|)) ^ (12 : ℕ) :=
      setIntegral_mono_on (twistedEuler_derivative_integrable r τ j n).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpoint
    _ = _ := by simp [twistedCutoffEulerBudget]

theorem twistedEuler_fourier_weighted (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (j : ℕ) (hj : j ≤ 10) (t : ℝ) :
    |t| ^ 2 * ‖𝓕 ((schwartzEuler^[j]) (twistedSchwartzPhi r τ)) t‖ ≤ twistedCutoffEulerBudget r τ := by
  let f := (schwartzEuler^[j]) (twistedSchwartzPhi r τ)
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he : (2 * Real.pi * |t|) ^ 2 * ‖𝓕 f t‖ =
      ‖𝓕 (iteratedDeriv 2 (f : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (f.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n hn ↦ twistedEuler_derivative_integrable r τ j n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ 2 * ‖𝓕 f t‖ := by
      gcongr
      nlinarith [abs_nonneg t]
    _ = _ := he
    _ ≤ ∫ x : ℝ, ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ := Real.norm_fourier_le_integral_norm _ _
    _ ≤ _ := twistedEuler_derivative_l1_bound r hr τ j 2 hj (by omega)

/-- Full-frequency source decay after the genuine short-column Mellin twists. -/
theorem twistedPhiFourier_log_derivative_global (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (j : ℕ) (hj : j ≤ 10) (a u : ℝ) :
    (1 + |a * Real.exp u|) ^ 2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp v)) u‖ ≤
        4 * twistedCutoffEulerBudget r τ := by
  rw [schwartzEuler_log_fourier]
  have hn : ‖𝓕 ((schwartzEuler^[j]) (twistedSchwartzPhi r τ)) (a * Real.exp u)‖ ≤ twistedCutoffEulerBudget r τ :=
    (Real.norm_fourier_le_integral_norm _ _).trans (twistedEuler_derivative_l1_bound r hr τ j 0 hj (by omega))
  have hw := twistedEuler_fourier_weighted r hr τ j hj (a * Real.exp u)
  have hm := mul_le_mul_of_nonneg_right (show (1 + |a * Real.exp u|) ^ 2 ≤
      2 * (1 + |a * Real.exp u| ^ 2) by nlinarith [sq_nonneg (|a * Real.exp u| - 1)])
    (norm_nonneg (𝓕 ((schwartzEuler^[j]) (twistedSchwartzPhi r τ)) (a * Real.exp u)))
  nlinarith only [hm, hn, hw]

end

end Erdos287.PairPrimeMoment
