import Erdos287.KuznetsovRadial.SameSignSchwartzHeat
import Erdos287.KuznetsovRadial.SameSignCosineSchwartz
import Erdos287.KuznetsovRadial.SameSignQuadrants

/-! The genuine full hyperbolic source integral and its exact native DI order normalization. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma norm_exp_mul_schwartzCoshVector_le (F : SchwartzMap ℝ ℂ) {ν : ℂ}
    (hν : |ν.re| ≤ 1) (u : ℝ) :
    ‖Complex.exp (ν * (u : ℂ)) * schwartzCoshVector F u‖ ≤
      (4 * SchwartzMap.seminorm ℂ 2 0 F) * Real.exp (-|u|) := by
  have he : (ν * (u : ℂ)).re ≤ |u| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg u) hν))
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  rw [norm_mul, Complex.norm_exp, Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos |u|)).mpr
  calc
    _ ≤ (Real.exp |u| * ‖schwartzCoshVector F u‖) * Real.exp |u| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)) (Real.exp_pos _).le
    _ = (Real.exp |u|) ^ 2 * ‖F (Real.cosh u)‖ := by dsimp only [schwartzCoshVector]; ring
    _ ≤ (2 * Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (exp_abs_le_two_cosh u) 2) (norm_nonneg _)
    _ = 4 * ((Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

lemma integrable_exp_mul_schwartzCoshVector (F : SchwartzMap ℝ ℂ) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * schwartzCoshVector F u) := by
  have hc : Continuous (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * schwartzCoshVector F u) :=
    (by fun_prop : Continuous (fun u : ℝ => Complex.exp (ν * (u : ℂ)))).mul (continuous_schwartzCoshVector F)
  exact integrable_of_abs_exp_bound hc (norm_exp_mul_schwartzCoshVector_le F hν)

def complexOrderSource {Y : ℝ} (g : LogTest Y) (ν : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)

lemma integrable_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) := by
  have hh := integrable_exp_mul_schwartzCoshVector (physicalCosineSchwartz g hY) hν
  change Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) *
    physicalCosineSchwartz g hY (Real.cosh u)) at hh
  simpa only [physicalCosineSchwartz_apply] using hh

lemma complexOrderSource_eq_cosh {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    complexOrderSource g ν = 2 * ∫ u : ℝ in Ici 0,
      Complex.cosh (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) := by
  have hh := integral_eq_positive_pair (integrable_complexOrderSource g hY hν)
  have he (u : ℝ) : Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) +
      Complex.exp (ν * ((-u : ℝ) : ℂ)) * physicalCosineSource g (Real.cosh (-u)) =
        (2 : ℂ) * (Complex.cosh (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) := by
    rw [Real.cosh_neg, Complex.ofReal_neg, mul_neg, ← add_mul, ← Complex.two_cosh]
    ring
  simp_rw [he] at hh
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi] at hh
  exact hh

/-- The complete hyperbolic source integral has exactly the native DI same-sign normalization. -/
theorem sameSignTransform_eq_neg_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform g.physical t = -complexOrderSource g (2 * Complex.I * t) := by
  have hbound : |(2 * Complex.I * t).re| ≤ 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [sameSignTransform_eq_orderCosine g hY ht hν hs, complexOrderSource_eq_cosh g hY hbound]
  ring

end

end Erdos287.KuznetsovRadial
