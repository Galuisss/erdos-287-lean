import Erdos287.SpectralKernel.Whittaker
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact Wronskian reduction for the genuine physical Bessel solution. -/

namespace Erdos287.SpectralKernel

noncomputable section

open Set

lemma whittakerSecond_eq_potential {r a y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) :
    whittakerSecond r a y =
      (a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2) * whittaker r a y := by
  have h := whittaker_eigen_equation hr hr' ha hy
  field_simp
  nlinarith only [h]

def whittakerWronskian (r a : ℝ) (c c' : ℝ → ℂ) (y : ℝ) : ℂ :=
  c y * (whittakerDerivative r a y : ℂ) - c' y * (whittaker r a y : ℂ)

theorem hasDerivAt_whittakerWronskian {r a y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) {c c' : ℝ → ℂ}
    (hc : HasDerivAt c (c' y) y)
    (hc' : HasDerivAt c' ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) * c y) y) :
    HasDerivAt (whittakerWronskian r a c c') 0 y := by
  have hw := (hasDerivAt_whittaker hr ha hy).ofReal_comp
  have hwd := (hasDerivAt_whittakerDerivative hr ha hy).ofReal_comp
  have heq := whittakerSecond_eq_potential hr hr' ha hy
  convert! (hc.mul hwd).sub (hc'.mul hw) using 1
  simp only [heq, Complex.ofReal_mul]
  ring

theorem whittakerWronskian_constant {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    {c c' : ℝ → ℂ} (hc : ∀ y, 0 < y → HasDerivAt c (c' y) y)
    (hc' : ∀ y, 0 < y → HasDerivAt c'
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) * c y) y) :
    ∃ W : ℂ, ∀ y, 0 < y → whittakerWronskian r a c c' y = W := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :=
    hasDerivAt_whittakerWronskian hr hr' ha hy (hc y hy) (hc' y hy)
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)

theorem eq_mul_whittaker_of_wronskian_zero {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
    {c c' : ℝ → ℂ} (hc : ∀ y, 0 < y → HasDerivAt c (c' y) y)
    (hW : ∀ y, 0 < y → whittakerWronskian r a c c' y = 0) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * (whittaker r a y : ℂ) := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun y => c y / (whittaker r a y : ℂ)) 0 y := by
    have hne : (whittaker r a y : ℂ) ≠ 0 := by exact_mod_cast (whittaker_pos r ha hy).ne'
    have hh := (hc y hy).div (hasDerivAt_whittaker hr ha hy).ofReal_comp hne
    have hz : c' y * (whittaker r a y : ℂ) - c y * (whittakerDerivative r a y : ℂ) = 0 := by
      have hw := hW y hy
      dsimp [whittakerWronskian] at hw
      linear_combination -hw
    simpa only [hz, zero_div, Pi.div_apply] using! hh
  obtain ⟨ρ, hρ⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)
  refine ⟨ρ, fun y hy => ?_⟩
  exact (div_eq_iff (by exact_mod_cast (whittaker_pos r ha hy).ne')).mp (hρ y hy)

end

end Erdos287.SpectralKernel
