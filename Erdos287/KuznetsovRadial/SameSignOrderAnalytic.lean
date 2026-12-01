import Erdos287.KuznetsovRadial.SameSignOrder

/-! Genuine analytic dependence of the native small-argument J kernel on every complex order. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open Set BesselTransform
open scoped Topology

set_option maxHeartbeats 1400000

lemma differentiableAt_nativeJ_order_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (N : ℕ) :
    ∀ ν : ℂ, -(N : ℝ) - 1 / 4 < ν.re → DifferentiableAt ℂ (fun z : ℂ => Complex.besselJ z x) ν := by
  induction N with
  | zero =>
    intro ν hν
    exact (hasDerivAt_native_besselJ_order_strip hx hx' (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)).differentiableAt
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

/-- Every negative integral order needed by the actual holomorphic residues is included. -/
theorem differentiable_nativeJ_order {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Differentiable ℂ (fun ν : ℂ => Complex.besselJ ν x) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_nativeJ_order_lower hx hx' N ν (by linarith)

theorem analyticAt_nativeJ_order {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (ν : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => Complex.besselJ z x) ν :=
  (differentiable_nativeJ_order hx hx').analyticAt ν

end

end Erdos287.KuznetsovRadial
