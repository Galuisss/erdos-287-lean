import Erdos287.BesselConnection.ProbeFourierBounds
import Erdos287.BesselConnection

/-! The two Gamma branches of the true high-frequency K kernel on the smooth probe window. -/

namespace Erdos287.SpectralProbe

noncomputable section

open BesselConnection BesselTransform BesselSeries
open scoped ComplexConjugate

def highArgument (v : ℝ) : ℝ := 2 * Real.pi / 1000 * Real.exp v
def highCoefficientMinus (t : ℝ) : ℂ :=
  Complex.Gamma ((t : ℂ) * Complex.I) / 2 *
    ((Real.pi / 1000 : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))
def highCoefficientPlus (t : ℝ) : ℂ :=
  Complex.Gamma (-((t : ℂ) * Complex.I)) / 2 *
    ((Real.pi / 1000 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)
def highLeading (t v : ℝ) : ℂ :=
  highCoefficientMinus t * logPhase (-t) v + highCoefficientPlus t * logPhase t v

lemma cpow_exp_imag (t v : ℝ) :
    (Real.exp v : ℂ) ^ ((t : ℂ) * Complex.I) = logPhase t v := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
  unfold logPhase
  congr 1
  push_cast
  ring

lemma cpow_highArgument (t v : ℝ) :
    ((highArgument v : ℂ) / 2) ^ ((t : ℂ) * Complex.I) =
      ((Real.pi / 1000 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) * logPhase t v := by
  have he : (highArgument v : ℂ) / 2 = ((Real.pi / 1000 : ℝ) : ℂ) * (Real.exp v : ℂ) := by
    unfold highArgument
    push_cast
    ring
  rw [he, Complex.mul_cpow_ofReal_nonneg (by positivity) (Real.exp_pos v).le, cpow_exp_imag]

lemma norm_Gamma_neg_imag (t : ℝ) :
    ‖Complex.Gamma (-((t : ℂ) * Complex.I))‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ := by
  have hc : conj ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by simp
  rw [← hc, Complex.Gamma_conj, Complex.norm_conj]

lemma norm_highCoefficientMinus (t : ℝ) :
    ‖highCoefficientMinus t‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 := by
  rw [highCoefficientMinus, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < Real.pi / 1000)]
  simp

lemma norm_highCoefficientPlus (t : ℝ) :
    ‖highCoefficientPlus t‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 := by
  rw [highCoefficientPlus, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < Real.pi / 1000),
    norm_Gamma_neg_imag]
  simp

lemma highArgument_pos (v : ℝ) : 0 < highArgument v := by unfold highArgument; positivity

lemma highArgument_le {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    highArgument v ≤ 1 / 60 := by
  have he : Real.exp v ≤ 2 := by
    have h := Real.exp_le_exp.mpr hv.2
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hp := mul_le_mul_of_nonneg_right Real.pi_le_four (Real.exp_pos v).le
  unfold highArgument
  nlinarith

/-- The true K kernel differs from its two leading Gamma waves by less than `10⁻⁴ |Gamma|`. -/
theorem norm_highKernel_sub_leading_le {t : ℝ} (ht : t ≠ 0) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    ‖K ((t : ℂ) * Complex.I) (highArgument v) - highLeading t v‖ ≤
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
  have hstrip : (t : ℂ) * Complex.I ∈ orderStrip := by norm_num [orderStrip]
  have hx := highArgument_pos v
  have hx' := highArgument_le hv
  have hm : ‖remainder (((highArgument v : ℂ) / 2) ^ 2)
      (-((t : ℂ) * Complex.I))‖ ≤ 1 / 10000 := by
    have h := norm_imaginary_remainder_lt (t := -t) hx.le hx'
    simpa only [Complex.ofReal_neg, neg_mul] using h.le
  have hp := (norm_imaginary_remainder_lt (t := t) hx.le hx').le
  have he := K_eq_gamma_expansion hstrip (sin_pi_imag_ne_zero ht) hx
    (show highArgument v < 1 / 4 by linarith)
  have he' : K ((t : ℂ) * Complex.I) (highArgument v) - highLeading t v =
      highCoefficientMinus t * logPhase (-t) v *
        remainder (((highArgument v : ℂ) / 2) ^ 2) (-((t : ℂ) * Complex.I)) +
      highCoefficientPlus t * logPhase t v *
        remainder (((highArgument v : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I) := by
    rw [he, show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by simp,
      cpow_highArgument, cpow_highArgument]
    unfold highLeading highCoefficientMinus highCoefficientPlus
    push_cast
    ring
  rw [he']
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_highCoefficientMinus, norm_highCoefficientPlus,
    norm_logPhase, norm_logPhase, mul_one]
  have hG := norm_nonneg (Complex.Gamma ((t : ℂ) * Complex.I))
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]

end
end Erdos287.SpectralProbe
