import Erdos287.ClassicalDI.Tests.Support
import Erdos287.ClassicalDI.Bessel.GenericCoercive

/-! The actual uniform-convolution test has the classical exceptional transform lower bound. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set BesselTransform

theorem logTest_exceptional_coercive {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤
      -(sameSignTransform (logTest Y hY).physical ((r : ℂ) * Complex.I) /
        (Real.cos (Real.pi * r) : ℂ)).re := by
  apply Bessel.sameSignTransform_exceptional_coercive (logTest Y hY) hY
  · intro u
    exact ⟨density_nonneg _, rfl⟩
  · change (∫ u : ℝ, density (u + Real.log (1000 * Y))) = 1
    rw [integral_add_right_eq_self, integral_density]
  · intro u hu
    have hphi : phi Y (Real.exp u) ≠ 0 := by
      simp only [phi, Real.exp_pos, ite_true, Real.log_exp]
      intro hz
      exact hu (by simp only [logTest, hz, Complex.ofReal_zero])
    have hs := (phi_support hY hphi).2
    have h := (le_div_iff₀ (by positivity : 0 < 800 * Y)).mp hs
    nlinarith
  · exact hr
  · exact hr'

end
end Erdos287.ClassicalDI.Tests
