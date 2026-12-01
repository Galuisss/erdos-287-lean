import Erdos287.KuznetsovRadial.SameSignSonineCosine
import Erdos287.DoubleHeight.WatsonGeometry

/-! The actual symmetric Fourier density of the fixed physical Watson cutoff. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def watsonCosineDensity (r : ℝ) : ℂ := (watsonCutoffDensity r + watsonCutoffDensity (-r)) / 2

lemma watsonCosineDensity_neg (r : ℝ) : watsonCosineDensity (-r) = watsonCosineDensity r := by
  simp only [watsonCosineDensity, neg_neg, add_comm]

lemma continuous_watsonCosineDensity : Continuous watsonCosineDensity := by
  have hc : Continuous watsonCutoffDensity := continuous_angularFourierDensity watsonCutoff_integrable
  exact (hc.add (hc.comp continuous_neg)).div_const 2

theorem integrable_watsonCosineDensity : Integrable watsonCosineDensity :=
  (watsonCutoffDensity_integrable.add watsonCutoffDensity_integrable.comp_neg).div_const 2

theorem integral_watsonCosineDensity : (∫ r : ℝ, watsonCosineDensity r) = 1 := by
  simp_rw [watsonCosineDensity, div_eq_mul_inv]
  rw [integral_mul_const, integral_add watsonCutoffDensity_integrable watsonCutoffDensity_integrable.comp_neg,
    integral_neg_eq_self, watsonCutoffDensity_mass]
  norm_num

theorem integral_watsonCosineDensity_positive : (∫ r : ℝ in Ioi 0, watsonCosineDensity r) = (1 / 2 : ℂ) := by
  have hh := integral_eq_positive_pair integrable_watsonCosineDensity
  simp_rw [watsonCosineDensity_neg, ← two_mul] at hh
  rw [integral_const_mul, integral_watsonCosineDensity] at hh
  linear_combination -hh / 2

lemma compact_watsonCutoff_scaled {D : ℝ} (hD : D ≠ 0) :
    HasCompactSupport (fun d : ℝ => watsonCutoff (d / D)) := by
  have hh := watsonCutoff_hasCompactSupport.comp_smul (inv_ne_zero hD)
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

lemma integrable_watsonCutoff_phase {D : ℝ} (hD : D ≠ 0) (s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))) := by
  have hc : Continuous (fun d : ℝ => watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))) :=
    (watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul (by fun_prop)
  exact hc.integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

/-- Exact ordinary cosine Fourier transform of the actual compact cutoff. -/
theorem integral_watsonCutoff_cos {D : ℝ} (hD : 0 < D) (s : ℝ) :
    (∫ d : ℝ, watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ))) =
      (2 * Real.pi * D : ℝ) • watsonCosineDensity (D * s) := by
  have he (d : ℝ) : watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ)) =
      (watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)) +
        watsonCutoff (d / D) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ))) / 2 := by
    have hh := exp_pair_eq_two_cos (((s * d : ℝ) : ℂ))
    rw [show Complex.I * (s : ℂ) * (d : ℂ) = (((s * d : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      show Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ) = -((((s * d : ℝ) : ℂ)) * Complex.I) by push_cast; ring]
    linear_combination -(watsonCutoff (d / D) / 2) * hh
  simp_rw [he]
  change (∫ d : ℝ, (watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)) +
    watsonCutoff (d / D) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ))) * (2 : ℂ)⁻¹) = _
  rw [integral_mul_const, integral_add (integrable_watsonCutoff_phase hD.ne' s) (integrable_watsonCutoff_phase hD.ne' (-s)),
    DoubleHeight.integral_watsonCutoff_phase hD s, DoubleHeight.integral_watsonCutoff_phase hD (-s)]
  simp only [watsonCosineDensity, mul_neg, neg_neg, Complex.real_smul]
  ring

end

end Erdos287.KuznetsovRadial
