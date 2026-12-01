import Erdos287.BFMCoefficients.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integrable frequency moments of the concrete Mellin densities. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open Complex MeasureTheory Set Filter BFMCoefficients KernelIntegrals

def frequency (s : ℝ) : ℂ := 1 + (s : ℂ) * Complex.I

@[simp] lemma frequency_re (s : ℝ) : (frequency s).re = 1 := by simp [frequency]

lemma norm_frequency_le (s : ℝ) : ‖frequency s‖ ≤ 1 + |s| := by
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
    _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs]

def weightedDensity (h : ℝ) (j r : ℕ) (s : ℝ) : ℂ :=
  mellinDensity h j s * frequency s ^ r

theorem weightedDensity_integrable {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r + 2 ≤ kernelDerivativeOrder + 1) : Integrable (weightedDensity h j r) := by
  have hm : Continuous (mellinDensity h j) :=
    (mellinCoefficient_continuous hh j).comp continuous_neg
  have hf : Continuous (weightedDensity h j r) := hm.mul (by unfold frequency; fun_prop)
  apply (integrable_inv_one_add_sq.const_mul (fourierDecayBudget h j (r + 2))).mono'
    hf.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have hbound := mellinCoefficient_weighted_bound hh j (r + 2) hr (-s)
  simp only [abs_neg] at hbound
  have hnorm : ‖weightedDensity h j r s‖ ≤ ‖mellinDensity h j s‖ * (1 + |s|) ^ r := by
    rw [weightedDensity, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_frequency_le s) r) (norm_nonneg _)
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  calc
    _ ≤ (‖mellinDensity h j s‖ * (1 + |s|) ^ r) * (1 + |s|) ^ 2 :=
      mul_le_mul hnorm (by nlinarith [abs_nonneg s, sq_abs s]) (by positivity) (by positivity)
    _ = (1 + |s|) ^ (r + 2) * ‖mellinCoefficient h j (-s)‖ := by
      rw [pow_add, mellinDensity]
      ring
    _ ≤ _ := hbound

theorem firstDensity_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (weightedDensity h j 1) :=
  weightedDensity_integrable hh j 1 (by unfold kernelDerivativeOrder; omega)

end

end Erdos287.SieveModelIntegral
