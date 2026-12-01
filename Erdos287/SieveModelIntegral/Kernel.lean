import Erdos287.SieveModelIntegral.Density
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact Laplace kernel behind the zero-prime Mellin model. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open Complex MeasureTheory Set BFMCoefficients

def rationalKernel (s t : ℝ) : ℂ := frequency s * frequency t / (frequency s + frequency t)

lemma mellinExponential_product (u s t : ℝ) :
    mellinExponential u s * mellinExponential u t =
      Complex.exp (-(frequency s + frequency t) * (u : ℂ)) := by
  rw [mellinExponential, mellinExponential, ← Complex.exp_add]
  congr 1
  dsimp [frequency]
  ring

theorem laplace_kernel (s t : ℝ) :
    (∫ u in Ioi (0 : ℝ), mellinExponential u s * mellinExponential u t) =
      (frequency s + frequency t)⁻¹ := by
  simp_rw [mellinExponential_product]
  rw [integral_exp_mul_complex_Ioi (by simp : (-(frequency s + frequency t)).re < 0) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

theorem mellinExponential_product_integrable (s t : ℝ) :
    IntegrableOn (fun u : ℝ => mellinExponential u s * mellinExponential u t) (Ioi 0) := by
  simp_rw [mellinExponential_product]
  exact integrableOn_exp_mul_complex_Ioi (by simp : (-(frequency s + frequency t)).re < 0) 0

theorem rationalKernel_integral (s t : ℝ) :
    rationalKernel s t = ∫ u in Ioi (0 : ℝ),
      (frequency s * mellinExponential u s) * (frequency t * mellinExponential u t) := by
  have heq : ∀ u : ℝ,
      (frequency s * mellinExponential u s) * (frequency t * mellinExponential u t) =
      (frequency s * frequency t) * (mellinExponential u s * mellinExponential u t) := by
    intro u
    ring
  simp_rw [heq]
  rw [integral_const_mul, laplace_kernel]
  rfl

end

end Erdos287.SieveModelIntegral
