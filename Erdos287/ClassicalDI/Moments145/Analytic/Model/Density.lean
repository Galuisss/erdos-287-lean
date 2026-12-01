import Erdos287.SieveModelIntegral.Kernel
import Erdos287.ClassicalDI.KernelData.Coefficients.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integrable frequency moments of the concrete Mellin densities. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals

theorem laplace_kernel (s t : ℝ) :
    (∫ u in Ioi (0 : ℝ), KernelData.Coefficients.mellinExponential u s *
      KernelData.Coefficients.mellinExponential u t) = (frequency s + frequency t)⁻¹ := by
  simpa only [KernelData.Coefficients.mellinExponential, BFMCoefficients.mellinExponential] using
    Erdos287.SieveModelIntegral.laplace_kernel s t

def weightedDensity (h : ℝ) (j r : ℕ) (s : ℝ) : ℂ :=
  KernelData.Coefficients.mellinDensity h j s * frequency s ^ r

theorem weightedDensity_integrable {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) : Integrable (weightedDensity h j r) := by
  have hm : Continuous (KernelData.Coefficients.mellinDensity h j) :=
    (KernelData.Coefficients.mellinCoefficient_continuous hh j).comp continuous_neg
  have hf : Continuous (weightedDensity h j r) := hm.mul (by unfold frequency; fun_prop)
  apply (integrable_inv_one_add_sq.const_mul (KernelData.Coefficients.fourierDecayBudget h j (r + 2))).mono'
    hf.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have hbound := KernelData.Coefficients.mellinCoefficient_weighted_bound hh j (r + 2) hr (-s)
  simp only [abs_neg] at hbound
  have hnorm : ‖weightedDensity h j r s‖ ≤ ‖KernelData.Coefficients.mellinDensity h j s‖ * (1 + |s|) ^ r := by
    rw [weightedDensity, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_frequency_le s) r) (norm_nonneg _)
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  calc
    _ ≤ (‖KernelData.Coefficients.mellinDensity h j s‖ * (1 + |s|) ^ r) * (1 + |s|) ^ 2 :=
      mul_le_mul hnorm (by nlinarith [abs_nonneg s, sq_abs s]) (by positivity) (by positivity)
    _ = (1 + |s|) ^ (r + 2) * ‖KernelData.Coefficients.mellinCoefficient h j (-s)‖ := by
      rw [pow_add, KernelData.Coefficients.mellinDensity]
      ring
    _ ≤ _ := hbound

theorem firstDensity_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (weightedDensity h j 1) :=
  weightedDensity_integrable hh j 1 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
