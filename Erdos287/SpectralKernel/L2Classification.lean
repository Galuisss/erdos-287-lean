import Erdos287.SpectralKernel.PolynomialClassification
import Erdos287.MaassPoincare.FourierODE.Growth

/-! Classification of the genuine square-integrable horocycle ODE solutions. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter

theorem eq_mul_K_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {r a Y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    (hODE : ∀ y, 0 < y → deriv (deriv c) y =
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * ((Real.sqrt y * K r (a * y) : ℝ) : ℂ) := by
  have hdc : ContDiffOn ℝ 1 (deriv c) (Ioi 0) := hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hfirst (y : ℝ) (hy : 0 < y) : HasDerivAt c (deriv c y) y :=
    ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have hsecond (y : ℝ) (hy : 0 < y) : HasDerivAt (deriv c)
      (((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y := by
    rw [← hODE y hy]
    exact ((hdc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨D, hD, hgrowth⟩ :=
    MaassPoincare.physical_ode_linear_growth_of_weighted_square_integrable hc hODE hL2
  apply eq_mul_whittaker_of_linear_growth hr hr' ha hfirst hsecond
    (show 0 ≤ 4 * D by positivity)
  filter_upwards [eventually_ge_atTop (max Y 1)] with y hy
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
  have hh := hgrowth y hy
  constructor <;> nlinarith [norm_nonneg (c y), norm_nonneg (deriv c y)]

end

end Erdos287.SpectralKernel
