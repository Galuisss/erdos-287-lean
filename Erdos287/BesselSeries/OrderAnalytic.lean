import Erdos287.BesselSeries.Bounds

/-! Termwise complex differentiation in the Bessel order. -/

namespace Erdos287.BesselSeries

noncomputable section

open scoped Topology

/-- A common open domain, containing the source strip `|Re z| ≤ 1/4`. -/
def orderDomain : Set ℂ := {z | -(1 / 2 : ℝ) < z.re}

lemma isOpen_orderDomain : IsOpen orderDomain :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isPreconnected_orderDomain : IsPreconnected orderDomain :=
  (convex_halfSpace_gt Complex.reLm.isLinear (-(1 / 2 : ℝ))).isPreconnected

/-- The derivative of the infinite remainder equals the series of actual term derivatives. -/
theorem hasDerivAt_remainder {w z : ℂ} (hw : 4 * ‖w‖ < 1)
    (hz : z ∈ orderDomain) :
    HasDerivAt (remainder w) (remainderDeriv w z) z := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 4 * ‖w‖) hw
  have hu : Summable (fun n : ℕ ↦ 2 * (4 * ‖w‖) ^ (n + 1)) :=
    (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left 2
  have hw' : 2 * ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_orderDomain
    isPreconnected_orderDomain
    (fun n y hy ↦ hasDerivAt_term (le_of_lt hy) w (n + 1))
    (fun n y hy ↦ norm_termDeriv_le (le_of_lt hy) w (n + 1))
    hz ((summable_term (le_of_lt hz) hw').comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)) hz

theorem deriv_remainder {w z : ℂ} (hw : 4 * ‖w‖ < 1) (hz : z ∈ orderDomain) :
    deriv (remainder w) z = remainderDeriv w z :=
  (hasDerivAt_remainder hw hz).deriv

/-- Analyticity is proved for the genuine convergent order series on an open half-plane. -/
theorem analyticOnNhd_remainder {w : ℂ} (hw : 4 * ‖w‖ < 1) :
    AnalyticOnNhd ℂ (remainder w) orderDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_orderDomain
  exact fun z hz ↦ (hasDerivAt_remainder hw hz).differentiableAt.differentiableWithinAt

end
end Erdos287.BesselSeries
