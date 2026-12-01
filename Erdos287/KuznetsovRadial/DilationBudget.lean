import Erdos287.KuznetsovRadial.DITestDilation
import Erdos287.BesselTransform.KLargeFrequency

/-! Exact logarithmic translations and polynomial budgets for physical test dilations. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set BesselTransform
open scoped Topology ContDiff BigOperators

set_option maxHeartbeats 1000000

def translatedLogProfile (f : ℝ → ℂ) (b : ℝ) : ℝ → ℂ := fun u => f (u - b)

lemma translatedLogProfile_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    ContDiff ℝ ∞ (translatedLogProfile f b) := hf.comp (contDiff_id.sub contDiff_const)

lemma translatedLogProfile_compact {f : ℝ → ℂ} (hf : HasCompactSupport f) (b : ℝ) :
    HasCompactSupport (translatedLogProfile f b) :=
  hf.comp_homeomorph (Homeomorph.addRight (-b))

lemma iteratedDeriv_translatedLogProfile (f : ℝ → ℂ) (b : ℝ) (j : ℕ) :
    iteratedDeriv j (translatedLogProfile f b) = translatedLogProfile (iteratedDeriv j f) b :=
  iteratedDeriv_comp_sub_const j f b

lemma integral_norm_translatedLogProfile (f : ℝ → ℂ) (b : ℝ) :
    (∫ u : ℝ, ‖translatedLogProfile f b u‖) = ∫ u : ℝ, ‖f u‖ :=
  integral_sub_right_eq_self (fun u => ‖f u‖) b

lemma tsupport_iteratedDeriv_subset_generic (f : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma abs_kCubicCoeff_le_power {V W : ℝ} (hV : 0 ≤ V) (hVW : V ≤ W) (hW : 1 ≤ W)
    (j : Fin 7) : |kCubicCoeff V j| ≤ 100 * W ^ 3 := by
  have hW0 : 0 ≤ W := by linarith
  have hV2 : V ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hV hVW 2
  have hV3 : V ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hV hVW 3
  have hW13 : W ≤ W ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hW (by norm_num : (1 : ℕ) ≤ 3)
  have hW23 : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hW (by norm_num : (2 : ℕ) ≤ 3)
  have hW3 : 1 ≤ W ^ 3 := one_le_pow₀ hW
  have hV3p : 0 ≤ V ^ 3 := pow_nonneg hV _
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V]

lemma norm_kTestOperator_cube_translated {Y c : ℝ} (g : LogTest Y) (hc : 1 ≤ c) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator (translatedLogProfile g.profile (Real.log c)))) u‖ ≤
      100 * c ^ 6 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile (u - Real.log c)‖ := by
  have hc0 : 0 < c := by linarith
  have hsmooth := translatedLogProfile_smooth g.smooth (Real.log c)
  rw [kTestOperator_cube_coefficients hsmooth, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [iteratedDeriv_translatedLogProfile]
  dsimp only [translatedLogProfile]
  rw [norm_mul]
  by_cases hz : iteratedDeriv (j : ℕ) g.profile (u - Real.log c) = 0
  · simp only [hz, norm_zero, mul_zero, le_refl]
  have hts := g.tsupport_iteratedDeriv_subset (j : ℕ) (subset_tsupport _ hz)
  have hexp : Real.exp u ≤ c := by
    have hs := g.small_on_tsupport hts
    have he : Real.exp u = Real.exp (u - Real.log c) * c := by
      calc
        _ = Real.exp ((u - Real.log c) + Real.log c) := by congr 1; ring
        _ = _ := by rw [Real.exp_add, Real.exp_log hc0]
    rw [he]
    calc
      _ ≤ (1 / 100 : ℝ) * c := mul_le_mul_of_nonneg_right hs hc0.le
      _ ≤ c := by linarith
  have hv := pow_le_pow_left₀ (Real.exp_pos u).le hexp 2
  have hW : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hcoeff := abs_kCubicCoeff_le_power (sq_nonneg (Real.exp u)) hv hW j
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hp : (c ^ 2) ^ 3 = c ^ 6 := by ring
  rw [hp] at hcoeff
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- The cubic Bessel adjoint on a translated source profile has only polynomial dilation loss. -/
theorem integral_norm_kTestOperator_cube_translated {Y c : ℝ} (g : LogTest Y) (hc : 1 ≤ c) :
    (∫ u : ℝ, ‖kTestOperator (kTestOperator (kTestOperator
      (translatedLogProfile g.profile (Real.log c)))) u‖) ≤
      100 * c ^ 6 * derivativeBudget g := by
  let f := translatedLogProfile g.profile (Real.log c)
  have hsmooth := kTestOperator_smooth (kTestOperator_smooth
    (kTestOperator_smooth (translatedLogProfile_smooth g.smooth (Real.log c))))
  have hcompact := kTestOperator_compact (kTestOperator_compact
    (kTestOperator_compact (translatedLogProfile_compact g.compact (Real.log c))))
  have hF : Integrable (kTestOperator (kTestOperator (kTestOperator f))) :=
    hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hj (j : Fin 7) : Integrable (fun u : ℝ =>
      ‖iteratedDeriv (j : ℕ) g.profile (u - Real.log c)‖) :=
    ((g.iteratedDeriv_integrable (j : ℕ)).norm).comp_sub_right (Real.log c)
  have hsum := (integrable_finsetSum Finset.univ (fun j _ => hj j)).const_mul (100 * c ^ 6)
  calc
    _ ≤ ∫ u : ℝ, 100 * c ^ 6 * ∑ j : Fin 7,
        ‖iteratedDeriv (j : ℕ) g.profile (u - Real.log c)‖ :=
      integral_mono hF.norm hsum (norm_kTestOperator_cube_translated g hc)
    _ = 100 * c ^ 6 * ∑ j : Fin 7, ∫ u : ℝ, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hj j)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ => ‖iteratedDeriv (j : ℕ) g.profile u‖) (Real.log c)
    _ = _ := by congr 1

end

end Erdos287.KuznetsovRadial
