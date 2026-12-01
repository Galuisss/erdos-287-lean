import Erdos287.SieveModelIntegral.Tensor
import Erdos287.ClassicalDI.Moments145.Analytic.Model.Laplace
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact tensorization of the one-coordinate Mellin model. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set Filter KernelData.Coefficients

def coordinateIntegrand (h : ℝ) (j l : ℕ) (st : ℝ × ℝ) : ℂ :=
  KernelData.Coefficients.mellinDensity h j st.1 * KernelData.Coefficients.mellinDensity h l st.2 * rationalKernel st.1 st.2

theorem coordinateIntegrand_integrable {h : ℝ} (hh : 0 < h) (j l : ℕ) :
    Integrable (coordinateIntegrand h j l) := by
  have hi := (laplaceIntegrand_integrable (firstDensity_integrable hh j)
    (firstDensity_integrable hh l)).integral_prod_right
  apply hi.congr
  apply Eventually.of_forall
  intro st
  have heq : (fun u : ℝ => laplaceIntegrand (weightedDensity h j 1) (weightedDensity h l 1) u st) =
      fun u => (weightedDensity h j 1 st.1 * weightedDensity h l 1 st.2) *
        (KernelData.Coefficients.mellinExponential u st.1 * KernelData.Coefficients.mellinExponential u st.2) := by
    funext u
    unfold laplaceIntegrand
    ring
  dsimp only [Function.uncurry]
  rw [heq, integral_const_mul, laplace_kernel]
  unfold coordinateIntegrand weightedDensity rationalKernel
  simp only [pow_one]
  ring

abbrev positiveOrthantMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Erdos287.SieveModelIntegral.positiveOrthantMeasure ι

def tensorIntegrand {ι : Type*} [Fintype ι] (h : ℝ) (j l : ι → ℕ)
    (st : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  ∏ i, coordinateIntegrand h (j i) (l i) (st.1 i, st.2 i)

theorem tensorIntegrand_integrable {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    (j l : ι → ℕ) : Integrable (tensorIntegrand h j l) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have hmp := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
  apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
  have hi := Integrable.fintype_prod (fun i => coordinateIntegrand_integrable hh (j i) (l i))
  rw [← volume_pi] at hi
  simpa only [tensorIntegrand, Function.comp_def, e, MeasurableEquiv.arrowProdEquivProdArrow,
    MeasurableEquiv.coe_mk, Equiv.arrowProdEquivProdArrow_apply, Prod.mk.eta] using hi

theorem tensor_model_integral {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    (j l : ι → ℕ) :
    (∫ st : (ι → ℝ) × (ι → ℝ), tensorIntegrand h j l st) =
      ∫ u : ι → ℝ, ∏ i, (KernelData.Coefficients.gridFactor (j i) (u i / h) : ℂ) * (KernelData.Coefficients.gridFactor (l i) (u i / h) : ℂ)
        ∂positiveOrthantMeasure ι := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have hmp := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
  rw [← hmp.integral_comp' (tensorIntegrand h j l)]
  change (∫ x : ι → ℝ × ℝ, ∏ i, coordinateIntegrand h (j i) (l i) (x i)) = _
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [coordinateIntegrand, one_coordinate_model_integral hh]
  exact (integral_fintype_prod_eq_prod
    (μ := fun _ : ι => volume.restrict (Ioi (0 : ℝ)))
    (fun i u => (KernelData.Coefficients.gridFactor (j i) (u / h) : ℂ) * (KernelData.Coefficients.gridFactor (l i) (u / h) : ℂ))).symm

theorem gridPair_integrable {h : ℝ} (hh : 0 < h) (j l : ℕ) :
    Integrable (fun u : ℝ => (KernelData.Coefficients.gridFactor j (u / h) : ℂ) * (KernelData.Coefficients.gridFactor l (u / h) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hi := (laplaceIntegrand_integrable (firstDensity_integrable hh j)
    (firstDensity_integrable hh l)).integral_prod_left
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  dsimp only [Function.uncurry]
  rw [gridFactor_mellin_inverse hh j hu, gridFactor_mellin_inverse hh l hu,
    ← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro st
  unfold laplaceIntegrand
  ring

theorem gridPair_tensor_integrable {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    (j l : ι → ℕ) :
    Integrable (fun u : ι → ℝ => ∏ i, (KernelData.Coefficients.gridFactor (j i) (u i / h) : ℂ) *
      (KernelData.Coefficients.gridFactor (l i) (u i / h) : ℂ)) (positiveOrthantMeasure ι) :=
  Integrable.fintype_prod (fun i => gridPair_integrable hh (j i) (l i))

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
