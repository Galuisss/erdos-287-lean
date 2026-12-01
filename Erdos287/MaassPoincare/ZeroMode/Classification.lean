module

public import Erdos287.MaassPoincare.ZeroMode.Euler
public import Erdos287.ScalarODE

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open Set

/-- Complete initial-data classification of the actual complex zero-mode Euler equation. -/
lemma eq_initialSolution {s : ℝ} (hs : s ≠ 0) {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y) :
    ∀ y, 0 < y → c y = initialSolution s (c 1) (cp 1) y ∧
      cp y = initialDerivative s (c 1) (cp 1) y := by
  have hV : ContinuousOn (fun y : ℝ => (((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  apply ScalarODE.eq_of_initial_data hV hc hcp
    (fun y hy => initialSolution_hasDerivAt s (c 1) (cp 1) hy)
    (fun y hy => initialDerivative_hasDerivAt s (c 1) (cp 1) hy) (by norm_num : (0 : ℝ) < 1)
  · exact (initialSolution_one s (c 1) (cp 1)).symm
  · exact (initialDerivative_one hs (c 1) (cp 1)).symm

lemma exists_power_combination {s : ℝ} (hs : s ≠ 0) {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y) :
    ∃ A B : ℂ, ∀ y, 0 < y → c y =
      A * power (1 / 2 + s) y + B * power (1 / 2 - s) y := by
  refine ⟨initialPlus s (c 1) (cp 1), c 1 - initialPlus s (c 1) (cp 1), fun y hy => ?_⟩
  exact (eq_initialSolution hs hc hcp y hy).1

end Erdos287.MaassPoincare.ZeroMode
