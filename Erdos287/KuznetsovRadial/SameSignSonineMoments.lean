import Erdos287.KuznetsovRadial.SameSignSonineSeries
import Erdos287.DoubleHeight.SonineScaledMoments

/-! Exact native factorial moments identify every actual Sonine integral term with the KG mass tail. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma sonineJointTerm_factor (d p s : ℝ) (q : ℕ × ℕ) :
    sonineJointTerm d p s q = fun r : ℝ =>
      (((-1 : ℂ) ^ q.1 * (d : ℂ) ^ (2 * q.1) * (-(p : ℂ) ^ 2 / 4) ^ q.2) /
        (((2 * q.1).factorial : ℂ) * (q.2.factorial : ℂ) * ((1 + q.2).factorial : ℂ))) *
          (((r ^ (2 * q.1) * (s ^ 2 - r ^ 2) ^ q.2 : ℝ) : ℂ)) := by
  funext r
  unfold sonineJointTerm natBesselSeriesTerm
  have he : ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ) =
      (-(p : ℂ) ^ 2 / 4) * (((s ^ 2 - r ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [he, mul_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [mul_pow]
  ring

lemma integral_sonineJointTerm_moment (d p s : ℝ) (q : ℕ × ℕ) :
    (∫ r : ℝ in 0..s, sonineJointTerm d p s q r) =
      (((-1 : ℂ) ^ q.1 * (d : ℂ) ^ (2 * q.1) * (-(p : ℂ) ^ 2 / 4) ^ q.2) /
        (((2 * q.1).factorial : ℂ) * (q.2.factorial : ℂ) * ((1 + q.2).factorial : ℂ))) *
      (((s ^ (2 * q.1 + 2 * q.2 + 1) *
        ((2 : ℝ) ^ (2 * q.2 + 1) * ((2 * q.1).factorial : ℝ) * (q.2.factorial : ℝ) *
          ((q.1 + q.2 + 1).factorial : ℝ) /
            ((q.1.factorial : ℝ) * ((2 * q.1 + 2 * q.2 + 2).factorial : ℝ))) : ℝ) : ℂ)) := by
  rw [sonineJointTerm_factor, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, DoubleHeight.integral_even_pow_sub_sq_pow_factorial]

/-- Each genuine Sonine integral coefficient is exactly the native positive-mass KG coefficient. -/
theorem integral_sonineJointTerm_eq_mass_tail (d p s : ℝ) (q : ℕ × ℕ) :
    -((p : ℂ) ^ 2 * (s : ℂ) / 2) * (∫ r : ℝ in 0..s, sonineJointTerm d p s q r) =
      kleinGordonCosTerm (d : ℂ) (p : ℂ) (s : ℂ) (q.1, q.2 + 1) := by
  rw [integral_sonineJointTerm_moment, kleinGordonCosTerm]
  have hp : (-(p : ℂ) ^ 2 / 4) ^ q.2 = (-1 : ℂ) ^ q.2 * (p : ℂ) ^ (2 * q.2) / (4 : ℂ) ^ q.2 := by
    rw [show -(p : ℂ) ^ 2 / 4 = (-1 : ℂ) * (p : ℂ) ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  have htwo : (2 : ℂ) ^ (2 * q.2 + 1) = 2 * (4 : ℂ) ^ q.2 := by
    rw [pow_add, pow_one, pow_mul]
    norm_num
    ring
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Prod.fst, Prod.snd]
  rw [hp, htwo, show 1 + q.2 = q.2 + 1 by omega,
    show q.1 + (q.2 + 1) = q.1 + q.2 + 1 by omega,
    show 2 * (q.1 + q.2 + 1) = 2 * q.1 + 2 * q.2 + 2 by omega,
    show 2 * (q.2 + 1) = 2 * q.2 + 2 by omega]
  simp only [mul_pow, pow_add, pow_one]
  have hj2 : (((2 * q.1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * q.1)
  have hk : ((q.2.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q.2
  field_simp [hj2, hk]
  <;> ring

end

end Erdos287.KuznetsovRadial
