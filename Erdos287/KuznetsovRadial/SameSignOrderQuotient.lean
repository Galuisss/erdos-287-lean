import Erdos287.KuznetsovRadial.SameSignTestHolomorphy

/-! The actual native DI integral written in the complex Bessel-order parameter. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

lemma sameSignTransform_eq_orderQuotient {Y : ℝ} (g : LogTest Y) {ν : ℂ} (hν : ν ≠ 0) :
    sameSignTransform g.physical (ν / (2 * Complex.I)) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
        (besselIntegral g ν - besselIntegral g (-ν)) := by
  let t : ℂ := ν / (2 * Complex.I)
  have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have ht : t ≠ 0 := div_ne_zero hν htwo
  have hp : 2 * Complex.I * t = ν := by dsimp [t]; field_simp
  have hm : -2 * Complex.I * t = -ν := by linear_combination -hp
  have hs : (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * t) =
      2 * Complex.sin ((Real.pi : ℂ) * ν / 2) := by
    have ha : (Real.pi : ℂ) * ν / 2 = ((Real.pi : ℂ) * t) * Complex.I := by
      rw [← hp]
      ring
    rw [ha, Complex.sin_mul_I]
    ring
  change sameSignTransform g.physical t = _
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ = ∫ u : ℝ, ((Real.pi : ℂ) / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * t))) *
        (Complex.besselJ ν (Real.exp u) * g.profile u -
          Complex.besselJ (-ν) (Real.exp u) * g.profile u) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      dsimp only
      rw [sameSignKernel, ite_eq_right ht, hp, hm]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
        (besselIntegral g ν - besselIntegral g (-ν)) := by
      rw [integral_const_mul, integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), hs]
      rfl

end
end Erdos287.KuznetsovRadial
