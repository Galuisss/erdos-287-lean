import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open MeasureTheory
set_option backward.isDefEq.respectTransparency false

def finiteL2Norm {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖z i‖ ^ 2)

theorem norm_toLp_eq_finiteL2Norm {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖WithLp.toLp 2 z‖ = finiteL2Norm z := by
  rw [finiteL2Norm, ← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (WithLp.toLp 2 z)]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

theorem finiteL2Norm_integral_le {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {μ : Measure X} (f : X → ι → ℂ)
    (hf : ∀ i, Integrable (fun x => f x i) μ) :
    finiteL2Norm (fun i => ∫ x, f x i ∂μ) ≤ ∫ x, finiteL2Norm (f x) ∂μ := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm
  have hi : Integrable f μ := Integrable.of_eval hf
  have hT : Integrable (fun x => T (f x)) μ := T.toContinuousLinearMap.integrable_comp hi
  have he : (∫ x, T (f x) ∂μ) = WithLp.toLp 2 (fun i => ∫ x, f x i ∂μ) := by
    calc
      _ = T (∫ x, f x ∂μ) := T.toContinuousLinearMap.integral_comp_comm hi
      _ = _ := by
        change WithLp.toLp 2 (∫ x, f x ∂μ) = WithLp.toLp 2 (fun i => ∫ x, f x i ∂μ)
        congr 1
        funext i
        exact eval_integral hf i
  have hn := norm_integral_le_integral_norm (μ := μ) (fun x => T (f x))
  change ‖∫ x, T (f x) ∂μ‖ ≤ ∫ x, ‖WithLp.toLp 2 (f x)‖ ∂μ at hn
  rw [he, norm_toLp_eq_finiteL2Norm] at hn
  simpa only [norm_toLp_eq_finiteL2Norm] using hn

theorem finiteL2Norm_integrable {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {μ : Measure X} (f : X → ι → ℂ)
    (hf : ∀ i, Integrable (fun x => f x i) μ) :
    Integrable (fun x => finiteL2Norm (f x)) μ := by
  have hi : Integrable f μ := Integrable.of_eval hf
  have ht := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.toContinuousLinearMap.integrable_comp hi
  change Integrable (fun x => WithLp.toLp 2 (f x)) μ at ht
  simpa only [norm_toLp_eq_finiteL2Norm] using ht.norm

end

end Erdos287.ClassicalDI.TypeI.Gram
