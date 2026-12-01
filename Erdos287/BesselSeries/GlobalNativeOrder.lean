import Erdos287.BesselSeries.GlobalOrderAnalytic
import Erdos287.KuznetsovRadial.SameSignOrder

/-! Entire dependence on the order of the native J function at every positive argument. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open Set BesselTransform BesselSeries
open scoped Topology

lemma hasDerivAt_nativeJ_order_strip_all_argument {x : ℝ} {z : ℂ} (hx : 0 < x)
    (hz : -(1 / 4 : ℝ) < z.re) :
    HasDerivAt (fun w : ℂ => Complex.besselJ w x) (orderJDeriv x z) z := by
  have hbase : (x : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (x : ℂ) / 2) (y := z) (Or.inl hbase)).hasDerivAt
  have hre : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos hre).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hΓ0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hR : DifferentiableAt ℂ (R x) z := by
    apply (hasDerivAt_remainder_all_argument (w := -((x : ℂ) / 2) ^ 2) ?_).differentiableAt
    change -(1 / 2 : ℝ) < z.re
    linarith
  have hd : HasDerivAt (orderJ x) (orderJDeriv x z) z := by
    convert! ((hp.mul (hΓ.inv hΓ0)).mul (hR.hasDerivAt.const_add 1)) using 1
    simp only [orderJDeriv, gammaInverseDeriv, mul_one, Function.comp_apply, id_eq, Pi.mul_apply, Pi.inv_apply]
    ring
  apply hd.congr_of_eventuallyEq
  have hs : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hs.mem_nhds hz] with w hw
  exact besselJ_eq_orderJ hw.le

lemma differentiableAt_nativeJ_order_lower_all_argument {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∀ ν : ℂ, -(N : ℝ) - 1 / 4 < ν.re → DifferentiableAt ℂ (fun z : ℂ => Complex.besselJ z x) ν := by
  induction N with
  | zero =>
    intro ν hν
    exact (hasDerivAt_nativeJ_order_strip_all_argument hx
      (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)).differentiableAt
  | succ N ih =>
    intro ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      simp only [Complex.add_re, Complex.one_re]
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hd1 := (ih (ν + 1) hν1).comp ν (differentiableAt_id.add_const (1 : ℂ))
    have hd2 := (ih (ν + 2) hν2).comp ν (differentiableAt_id.add_const (2 : ℂ))
    have hc : DifferentiableAt ℂ (fun z : ℂ => 2 * (z + 1) / (x : ℂ)) ν := by fun_prop
    have he : (fun z : ℂ => Complex.besselJ z x) =
        fun z : ℂ => (2 * (z + 1) / (x : ℂ)) * Complex.besselJ (z + 1) x - Complex.besselJ (z + 2) x := by
      funext z
      exact nativeJ_order_recurrence z x (Complex.ofReal_ne_zero.mpr hx.ne')
    rw [he]
    exact (hc.mul hd1).sub hd2

theorem differentiable_nativeJ_order_pos {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν : ℂ => Complex.besselJ ν (x : ℂ)) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_nativeJ_order_lower_all_argument hx N ν (by linarith)

theorem analyticAt_nativeJ_order_pos {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => Complex.besselJ z (x : ℂ)) ν :=
  (differentiable_nativeJ_order_pos hx).analyticAt ν

end
end Erdos287.KuznetsovRadial
