module

public import Erdos287.KuznetsovRadial.AngularFourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! One concrete smooth compact physical cutoff and its genuine Fourier density. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

def watsonCutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def watsonCutoff (d : ℝ) : ℂ := (watsonCutoffBump d : ℂ)

theorem watsonCutoff_contDiff : ContDiff ℝ ∞ watsonCutoff :=
  Complex.ofRealCLM.contDiff.comp watsonCutoffBump.contDiff

theorem watsonCutoff_support {d : ℝ} (hd : watsonCutoff d ≠ 0) : -2 ≤ d ∧ d ≤ 2 := by
  have hb : watsonCutoffBump d ≠ 0 := by
    intro h
    exact hd (by simp only [watsonCutoff, h, Complex.ofReal_zero])
  have hmem : d ∈ Function.support watsonCutoffBump := hb
  rw [ContDiffBump.support_eq] at hmem
  have hh : |d| < 2 := by simpa only [watsonCutoffBump, Metric.mem_ball, Real.dist_eq, sub_zero] using hmem
  exact ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩

theorem watsonCutoff_hasCompactSupport : HasCompactSupport watsonCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ => watsonCutoff_support)

theorem watsonCutoff_norm_le_one (d : ℝ) : ‖watsonCutoff d‖ ≤ 1 := by
  rw [watsonCutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg watsonCutoffBump.nonneg]
  exact watsonCutoffBump.le_one

theorem watsonCutoff_zero : watsonCutoff 0 = 1 := by
  have h : watsonCutoffBump (0 : ℝ) = 1 := watsonCutoffBump.one_of_mem_closedBall (by simp [watsonCutoffBump])
  simp only [watsonCutoff, h, Complex.ofReal_one]

lemma watsonCutoff_iteratedDeriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j watsonCutoff) := by
  induction j with
  | zero => exact watsonCutoff_hasCompactSupport
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem watsonCutoff_iteratedDeriv_integrable (j : ℕ) : Integrable (iteratedDeriv j watsonCutoff) :=
  (ContDiff.continuous_iteratedDeriv j watsonCutoff_contDiff (by simp)).integrable_of_hasCompactSupport
    (watsonCutoff_iteratedDeriv_compact j)

theorem watsonCutoff_integrable : Integrable watsonCutoff :=
  watsonCutoff_contDiff.continuous.integrable_of_hasCompactSupport watsonCutoff_hasCompactSupport

theorem watsonCutoff_fourier_integrable : Integrable (𝓕 watsonCutoff) := by
  let C := (∫ d : ℝ, ‖watsonCutoff d‖) + (4 * Real.pi ^ 2)⁻¹ *
    ∫ d : ℝ, ‖iteratedDeriv 2 watsonCutoff d‖
  have hc : Continuous (𝓕 watsonCutoff) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ watsonCutoff_integrable
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  simpa only [C, mul_comm] using Real.one_add_sq_mul_norm_fourier_le
    (watsonCutoff_contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
    (fun j _ => watsonCutoff_iteratedDeriv_integrable j) t

def watsonCutoffDensity : ℝ → ℂ := angularFourierDensity watsonCutoff

theorem watsonCutoffDensity_integrable : Integrable watsonCutoffDensity :=
  angularFourierDensity_integrable watsonCutoff_fourier_integrable

theorem watsonCutoffDensity_mass : (∫ s : ℝ, watsonCutoffDensity s) = 1 := by
  rw [watsonCutoffDensity, angularFourierDensity_mass watsonCutoff_integrable
    watsonCutoff_fourier_integrable watsonCutoff_contDiff.continuous.continuousAt, watsonCutoff_zero]

end

end Erdos287.KuznetsovRadial
