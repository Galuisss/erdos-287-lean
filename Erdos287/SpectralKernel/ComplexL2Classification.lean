import Erdos287.SpectralKernel.ComplexDecay
import Erdos287.ScalarODE.DecayingSolution
import Erdos287.MaassPoincare.FourierODE.Growth

/-! Genuine complex-order Bessel classification from the actual weighted cusp square mass. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter

theorem eq_mul_complexK_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    {a Y : ℝ} (ha : 0 < a)
    (hODE : ∀ y, 0 < y → deriv (deriv c) y =
      ((a : ℂ) ^ 2 + (ν ^ 2 - 1 / 4) / (y : ℂ) ^ 2) * c y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * ((Real.sqrt y : ℂ) * BesselTransform.K ν (a * y)) := by
  let V : ℝ → ℂ := fun y => (a : ℂ) ^ 2 + (ν ^ 2 - 1 / 4) / (y : ℂ) ^ 2
  have hV : ContinuousOn V (Ioi (0 : ℝ)) := by
    apply continuousOn_const.add
    exact continuousOn_const.div
      ((Complex.continuous_ofReal.comp continuous_id).continuousOn.pow 2)
      (fun y hy => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)))
  have hdc : ContDiffOn ℝ 1 (deriv c) (Ioi 0) := hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hfirst (y : ℝ) (hy : 0 < y) : HasDerivAt c (deriv c y) y :=
    ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have hsecond (y : ℝ) (hy : 0 < y) : HasDerivAt (deriv c) (V y * c y) y := by
    rw [← hODE y hy]
    exact ((hdc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  let B : ℝ := a ^ 2 + ‖ν ^ 2 - 1 / 4‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound (y : ℝ) (hy : max Y 1 ≤ y) : ‖deriv (deriv c) y‖ ≤ B * ‖c y‖ := by
    have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
    have hy0 : 0 < y := by linarith
    rw [hODE y hy0, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ‖(a : ℂ) ^ 2‖ + ‖(ν ^ 2 - 1 / 4) / (y : ℂ) ^ 2‖ := norm_add_le _ _
      _ = a ^ 2 + ‖ν ^ 2 - 1 / 4‖ / y ^ 2 := by
        simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ B := by
        have hy2 : 1 ≤ y ^ 2 := by nlinarith
        have hh : ‖ν ^ 2 - 1 / 4‖ / y ^ 2 ≤ ‖ν ^ 2 - 1 / 4‖ :=
          div_le_self (norm_nonneg (ν ^ 2 - 1 / 4)) hy2
        dsimp only [B]
        linarith only [hh]
  obtain ⟨D, hD, hgrowth⟩ := MaassPoincare.ode_cauchy_linear_growth_of_weighted_square_integrable hc hB hbound hL2
  have hpoly : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ (4 * D) * y ∧ ‖deriv c y‖ ≤ (4 * D) * y := by
    filter_upwards [eventually_ge_atTop (max Y 1)] with y hy
    have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
    have hh := hgrowth y hy
    constructor <;> nlinarith [norm_nonneg (c y), norm_nonneg (deriv c y)]
  have hk (y : ℝ) (hy : 0 < y) := hasDerivAt_complexWhittaker ν ha hy
  have hkp (y : ℝ) (hy : 0 < y) :
      HasDerivAt (complexWhittakerDerivative ν a) (V y * complexWhittaker ν a y) y := by
    rw [← complexWhittakerSecond_eq_potential ν ha hy]
    exact hasDerivAt_complexWhittakerDerivative ν ha hy
  obtain ⟨y₀, hy₀, hn₀⟩ := complexWhittaker_nontrivial hν ha
  obtain ⟨ρ, hρ⟩ := ScalarODE.eq_mul_of_linear_growth_of_decaying_solution hV hfirst hsecond hk hkp
    (show 0 ≤ 4 * D by positivity) hpoly (tendsto_mul_norm_complexWhittaker ν ha)
    (tendsto_mul_norm_complexWhittakerDerivative ν ha) hy₀ hn₀
  refine ⟨ρ, fun y hy => ?_⟩
  simpa only [complexWhittaker, Real.sqrt_eq_rpow] using (hρ y hy).1

end

end Erdos287.SpectralKernel
