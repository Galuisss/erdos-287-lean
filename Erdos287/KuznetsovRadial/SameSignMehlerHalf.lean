import Erdos287.KuznetsovRadial.SameSignMehlerComplex
import Erdos287.KuznetsovRadial.SameSignQuadrants

/-! The actual positive-height Mehler kernel for every native K order in the full strip. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma integrable_mehlerRow_complex {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (ν * (v : ℂ)) * mehlerRow A v) := by
  apply ((integrable_mehlerComplexJoint hν A).integral_prod_left.const_mul (Real.pi : ℂ)⁻¹).congr
  apply Eventually.of_forall
  intro v
  dsimp only
  simp_rw [mehlerComplexJoint_eq, integral_const_mul, integral_mehlerSechJoint]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

def mehlerCoshRow (ν : ℂ) (A : ℝ) : ℂ :=
  ∫ v : ℝ in Ioi 0, Complex.cosh (ν * (v : ℂ)) * mehlerRow A v

lemma mehlerRow_even (A v : ℝ) : mehlerRow A (-v) = mehlerRow A v := by
  simp only [mehlerRow, Real.sinh_neg, neg_sq]

/-- Native half-line Mehler identity on the complete complex order strip. -/
theorem mehlerCoshRow_eq_angular {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    mehlerCoshRow ν A = (1 / 2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹ *
      ∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ := by
  have hh := integral_eq_positive_pair (integrable_mehlerRow_complex hν A)
  have he (v : ℝ) : Complex.exp (ν * (v : ℂ)) * mehlerRow A v +
      Complex.exp (ν * ((-v : ℝ) : ℂ)) * mehlerRow A (-v) =
        (2 : ℂ) * (Complex.cosh (ν * (v : ℂ)) * mehlerRow A v) := by
    rw [mehlerRow_even, Complex.ofReal_neg, mul_neg, ← add_mul, ← Complex.two_cosh]
    ring
  simp_rw [he] at hh
  rw [integral_const_mul, integral_mehlerRow_complex hν] at hh
  change (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹ *
    (∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ) = 2 * mehlerCoshRow ν A at hh
  linear_combination -hh / 2

lemma integrable_mehlerCoshRow {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    IntegrableOn (fun v : ℝ => Complex.cosh (ν * (v : ℂ)) * mehlerRow A v) (Ioi 0) := by
  have hn : |(-ν).re| < 1 := by simpa only [Complex.neg_re, abs_neg] using hν
  apply (((integrable_mehlerRow_complex hν A).add (integrable_mehlerRow_complex hn A)).div_const
    (2 : ℂ)).integrableOn.congr
  apply Eventually.of_forall
  intro v
  simp only [neg_mul, Pi.add_apply]
  rw [← add_mul, ← Complex.two_cosh]
  ring

end

end Erdos287.KuznetsovRadial
