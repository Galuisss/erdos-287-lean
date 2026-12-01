import Erdos287.RootDistributionReduction.PlaneFourierWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set
open scoped SchwartzMap FourierTransform ContDiff LineDeriv

theorem norm_derivative_lineDeriv_le (f : 𝓢(ℂ, ℂ)) (d z : ℂ) (n : ℕ) (hd : ‖d‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n ((∂_{d} f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) (f : ℂ → ℂ) z‖ := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (f : ℂ → ℂ)) := (SchwartzMap.fderivCLM ℝ ℂ ℂ f).smooth ⊤
  change ‖iteratedFDeriv ℝ n (fun w ↦ fderiv ℝ (f : ℂ → ℂ) w d) z‖ ≤ _
  have hh := norm_iteratedFDeriv_clm_apply_const (c := d) (x := z) hfd.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_fderiv] at hh
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hd)

theorem norm_derivative_planeElliptic_le (f : 𝓢(ℂ, ℂ)) (d z : ℂ) (n : ℕ) (hd : ‖d‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n (planeElliptic d f : ℂ → ℂ) z‖ ≤
      ‖iteratedFDeriv ℝ n (f : ℂ → ℂ) z‖ + ‖iteratedFDeriv ℝ (n + 2) (f : ℂ → ℂ) z‖ := by
  change ‖iteratedFDeriv ℝ n ((f : ℂ → ℂ) - ((∂_{d} (∂_{d} f) : 𝓢(ℂ, ℂ)) : ℂ → ℂ)) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((f.smooth ⊤).of_le (by simp)).contDiffAt
    (((∂_{d} (∂_{d} f) : 𝓢(ℂ, ℂ)).smooth ⊤).of_le (by simp)).contDiffAt]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  exact (norm_derivative_lineDeriv_le (∂_{d} f) d z n hd).trans
    (norm_derivative_lineDeriv_le f d z (n + 1) hd)

theorem norm_derivative_planeElliptic_iterate_le (f : 𝓢(ℂ, ℂ)) (d z : ℂ) (hd : ‖d‖ ≤ 1)
    (m n : ℕ) {C : ℝ}
    (h : ∀ i ≤ n + 2 * m, ‖iteratedFDeriv ℝ i (f : ℂ → ℂ) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n ((planeElliptic d)^[m] f : ℂ → ℂ) z‖ ≤ (2 : ℝ) ^ m * C := by
  induction m generalizing n with
  | zero => simpa using h n (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    apply (norm_derivative_planeElliptic_le _ d z n hd).trans
    have h₁ := ih n (fun i hi ↦ h i (by omega))
    have h₂ := ih (n + 2) (fun i hi ↦ h i (by omega))
    rw [pow_succ]
    linarith only [h₁, h₂]

theorem norm_planeFourierControl_le (f : 𝓢(ℂ, ℂ)) (z : ℂ) {C : ℝ}
    (h : ∀ i ≤ 10, ‖iteratedFDeriv ℝ i (f : ℂ → ℂ) z‖ ≤ C) :
    ‖planeFourierControl f z‖ ≤ 32 * C := by
  have hb (i : ℕ) (hi : i ≤ 8) : ‖iteratedFDeriv ℝ i (planeElliptic Complex.I f : ℂ → ℂ) z‖ ≤ 2 * C := by
    apply (norm_derivative_planeElliptic_le f Complex.I z i (by simp)).trans
    have h₁ := h i (by omega)
    have h₂ := h (i + 2) (by omega)
    linarith only [h₁, h₂]
  have hh := norm_derivative_planeElliptic_iterate_le (planeElliptic Complex.I f) (1 : ℂ) z
    (by simp) 4 0 (fun i hi ↦ hb i (by omega))
  simpa only [norm_iteratedFDeriv_zero, planeFourierControl, show (2 : ℝ) ^ (4 : ℕ) * (2 * C) = 32 * C by ring] using hh

theorem tsupport_planeElliptic_subset (d : ℂ) (f : 𝓢(ℂ, ℂ)) :
    tsupport (planeElliptic d f : ℂ → ℂ) ⊆ tsupport (f : ℂ → ℂ) := by
  change tsupport ((f : ℂ → ℂ) - ((∂_{d} (∂_{d} f) : 𝓢(ℂ, ℂ)) : ℂ → ℂ)) ⊆ _
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hh
  have hf : f z = 0 := by by_contra hn; exact hh (subset_tsupport _ hn)
  have hD : (∂_{d} (∂_{d} f) : 𝓢(ℂ, ℂ)) z = 0 := by
    by_contra hn
    exact hh ((SchwartzMap.tsupport_lineDerivOp_subset d _).trans
      (SchwartzMap.tsupport_lineDerivOp_subset d f) (subset_tsupport _ hn))
  exact hz (by change f z - (∂_{d} (∂_{d} f) : 𝓢(ℂ, ℂ)) z = 0; rw [hf, hD, sub_self])

theorem tsupport_planeElliptic_iterate_subset (d : ℂ) (f : 𝓢(ℂ, ℂ)) (m : ℕ) :
    tsupport ((planeElliptic d)^[m] f : ℂ → ℂ) ⊆ tsupport (f : ℂ → ℂ) := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_planeElliptic_subset d _).trans ih

theorem tsupport_planeFourierControl_subset (f : 𝓢(ℂ, ℂ)) :
    tsupport (planeFourierControl f : ℂ → ℂ) ⊆ tsupport (f : ℂ → ℂ) :=
  (tsupport_planeElliptic_iterate_subset 1 _ 4).trans (tsupport_planeElliptic_subset Complex.I f)

end

end Erdos287.PairPrimeMoment
