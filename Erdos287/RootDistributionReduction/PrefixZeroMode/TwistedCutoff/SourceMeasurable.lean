import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedSource
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory BesselTransform
open scoped SchwartzMap FourierTransform

theorem continuous_mellinTwist_iteratedDeriv {Y : ℝ} (g : BesselTransform.LogTest Y) (j : ℕ) :
    Continuous (fun p : ℂ × ℝ ↦
      iteratedDeriv j (g.mellinTwist (-2 * Real.pi * p.1.re)).profile p.2) := by
  have he (p : ℂ × ℝ) : iteratedDeriv j (g.mellinTwist (-2 * Real.pi * p.1.re)).profile p.2 =
      ∑ i ∈ range (j + 1), (j.choose i : ℂ) *
        ((-Complex.I * ((-2 * Real.pi * p.1.re : ℝ) : ℂ)) ^ i *
          logMellinPhase (-2 * Real.pi * p.1.re) (Real.log Y) p.2) *
            iteratedDeriv (j - i) g.profile p.2 := by
    change iteratedDeriv j (logMellinPhase (-2 * Real.pi * p.1.re) (Real.log Y) * g.profile) p.2 = _
    rw [iteratedDeriv_mul ((contDiff_logMellinPhase _ _).contDiffAt.of_le (by simp))
      (g.smooth.contDiffAt.of_le (by simp))]
    apply sum_congr rfl
    intro i hi
    rw [iteratedDeriv_logMellinPhase]
  rw [funext he]
  apply continuous_finsetSum
  intro i hi
  have hD : Continuous (fun p : ℂ × ℝ ↦ iteratedDeriv (j - i) g.profile p.2) :=
    (g.smooth.continuous_iteratedDeriv (j - i) (by simp)).comp continuous_snd
  have hp : Continuous (fun p : ℂ × ℝ ↦ logMellinPhase (-2 * Real.pi * p.1.re) (Real.log Y) p.2) := by
    unfold logMellinPhase
    fun_prop
  fun_prop

theorem stronglyMeasurable_mellinTwist_budget {Y : ℝ} (g : BesselTransform.LogTest Y) :
    StronglyMeasurable (fun ξ : ℂ ↦ BesselTransform.derivativeBudget (g.mellinTwist (-2 * Real.pi * ξ.re))) := by
  change StronglyMeasurable (fun ξ : ℂ ↦ ∑ j ∈ range 7,
    ∫ u : ℝ, ‖iteratedDeriv j (g.mellinTwist (-2 * Real.pi * ξ.re)).profile u‖)
  have h : StronglyMeasurable (∑ j ∈ range 7, (fun ξ : ℂ ↦
      ∫ u : ℝ, ‖iteratedDeriv j (g.mellinTwist (-2 * Real.pi * ξ.re)).profile u‖)) :=
    Finset.stronglyMeasurable_sum (range 7) (fun j hj ↦
      ((continuous_mellinTwist_iteratedDeriv g j).norm.stronglyMeasurable).integral_prod_right')
  convert h using 1
  ext ξ
  simp only [Finset.sum_apply]

theorem twistedPoissonMellinSource_budget_stronglyMeasurable (τ a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) :
    StronglyMeasurable (fun ξ : ℂ ↦
      BesselTransform.derivativeBudget (twistedPoissonMellinSource DICutoff.order τ a Y hY ξ)) := by
  simp_rw [twistedPoissonMellinSource, scaledSourceLogTest_derivativeBudget]
  exact (𝓕 (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a)).continuous.norm.stronglyMeasurable.mul
    (stronglyMeasurable_mellinTwist_budget (poissonBumpLogTest DICutoff.order Y hY))

theorem twistedPoissonMellinSource_budget_integrable (τ a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) :
    Integrable (fun ξ : ℂ ↦ BesselTransform.derivativeBudget
      (twistedPoissonMellinSource DICutoff.order τ a Y hY ξ)) := by
  apply (planeCauchyKernel_integrable.const_mul
    (fixedSourceConstant ^ (14 : ℕ) * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2)).mono'
    (twistedPoissonMellinSource_budget_stronglyMeasurable τ a hY).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (BesselTransform.derivativeBudget_nonneg _)]
    simpa only [planeCauchyKernel, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using
      twistedPoissonMellinSource_derivativeBudget_fixed τ a hY ξ

end

end Erdos287.PairPrimeMoment
