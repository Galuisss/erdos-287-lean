import Erdos287.BesselSeries.SmallArgument
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Holomorphic dependence of the native I function on its order near the source strip. -/

namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

open BesselSeries

/-- The native I series is holomorphic in its order on the denominator half-plane. -/
theorem differentiableOn_I_order {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    DifferentiableOn ℂ (fun ν => I ν x) orderDomain := by
  have ha : ((x : ℂ) / 2) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
  have hw : 4 * ‖((x : ℂ) / 2) ^ 2‖ < 1 := by
    rw [norm_square_argument hx.le]
    nlinarith
  intro ν hν
  have hν' : -(1 / 2 : ℝ) < ν.re := hν
  have hg : 0 < (ν + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => ((x : ℂ) / 2) ^ z) ν :=
    differentiableAt_id.const_cpow (Or.inl ha)
  have hGamma : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) ν :=
    (Complex.hasDerivAt_Gamma_of_re_pos hg).differentiableAt.comp ν
      (differentiableAt_id.add_const 1)
  have hrem := (hasDerivAt_remainder hw hν).differentiableAt
  have hd := (hpow.div hGamma (Complex.Gamma_ne_zero_of_re_pos hg)).mul
    (differentiableAt_const (1 : ℂ) |>.add hrem)
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_orderDomain.mem_nhds hν] with z hz
  exact I_eq_prefactor_mul_remainder (x := (x : ℂ)) (le_of_lt hz)

theorem analyticOnNhd_I_order {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    AnalyticOnNhd ℂ (fun ν => I ν x) orderDomain :=
  (differentiableOn_I_order hx hx').analyticOnNhd isOpen_orderDomain

end
end Erdos287.BesselConnection
