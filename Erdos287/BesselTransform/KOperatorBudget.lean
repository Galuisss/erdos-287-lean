import Erdos287.BesselTransform.KOperatorAlgebra
import Erdos287.BesselTransform.LogSeries

/-! A concrete finite L¹ budget for the six-derivative Bessel test operator. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators ContDiff

lemma kMode_eq_power (f : ℝ → ℂ) (k j : ℕ) (u : ℝ) :
    kMode f k j u = ((Real.exp u : ℂ) ^ 2) ^ k * iteratedDeriv j f u := by
  rw [kMode, Complex.exp_nat_mul, ← Complex.ofReal_exp, pow_mul]

/-- The seven explicit coefficients of the cubic adjoint operator, at `V = x²`. -/
def kCubicCoeff (V : ℝ) (j : Fin 7) : ℝ :=
  match (j : ℕ) with
  | 0 => V ^ 3 - 20 * V ^ 2 + 16 * V
  | 1 => 32 * V - 12 * V ^ 2
  | 2 => 28 * V - 3 * V ^ 2
  | 3 => 12 * V
  | 4 => 3 * V
  | 5 => 0
  | _ => -1

lemma abs_kCubicCoeff_le {V : ℝ} (hV : 0 ≤ V) (hV' : V ≤ 1) (j : Fin 7) :
    |kCubicCoeff V j| ≤ 100 := by
  have h₂ : V ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hV hV' 2
  have h₃ : V ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hV hV' 3
  have h₃p : 0 ≤ V ^ 3 := pow_nonneg hV _
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V]

lemma kTestOperator_cube_coefficients {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    kTestOperator (kTestOperator (kTestOperator f)) u =
      ∑ j : Fin 7, (kCubicCoeff (Real.exp u ^ 2) j : ℂ) * iteratedDeriv (j : ℕ) f u := by
  rw [kTestOperator_cube hf]
  simp only [kMode_eq_power]
  norm_num [Fin.sum_univ_succ, kCubicCoeff]
  ring

/-- The exact cubic operator costs at most the fixed source six-derivative norm budget. -/
lemma norm_kTestOperator_cube_le {Y : ℝ} (g : LogTest Y) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖ ≤
      100 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
  rw [kTestOperator_cube_coefficients g.smooth]
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) * iteratedDeriv (j : ℕ) g.profile u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, 100 * ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      by_cases hu : iteratedDeriv (j : ℕ) g.profile u = 0
      · simp [hu]
      · have hts := g.tsupport_iteratedDeriv_subset (j : ℕ) (subset_tsupport _ hu)
        have hs := g.small_on_tsupport hts
        have hsq := BesselSeries.small_argument_sq (Real.exp_pos u).le hs
        have hV : Real.exp u ^ 2 ≤ 1 := by linarith
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_kCubicCoeff_le (sq_nonneg _) hV j) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-- The fixed numerical loss for the actual threefold differential operator. -/
theorem integral_norm_kTestOperator_cube_le {Y : ℝ} (g : LogTest Y) :
    (∫ u : ℝ, ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖) ≤
      100 * derivativeBudget g := by
  have hsmooth := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth g.smooth))
  have hcompact := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact g.compact))
  have hi : Integrable (kTestOperator (kTestOperator (kTestOperator g.profile))) volume :=
    hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hsum : Integrable (fun u : ℝ ↦ 100 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖) :=
    (integrable_finsetSum Finset.univ (fun (j : Fin 7) _ ↦ (g.iteratedDeriv_integrable (j : ℕ)).norm)).const_mul 100
  calc
    _ ≤ ∫ u : ℝ, 100 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ :=
      integral_mono hi.norm hsum (norm_kTestOperator_cube_le g)
    _ = 100 * ∑ j : Fin 7, ∫ u : ℝ, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      rw [integral_const_mul, integral_finsetSum _ (fun (j : Fin 7) _ ↦ (g.iteratedDeriv_integrable (j : ℕ)).norm)]
    _ = _ := by congr 1

end
end Erdos287.BesselTransform
