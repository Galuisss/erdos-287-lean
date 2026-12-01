module

public import Erdos287.TauCetiPort.Smooth.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open scoped ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual decaying Fourier phase in upper-half-plane coordinates. -/
def decayPhase (n : ℤ) (v : ℝ) : ℂ →L[ℝ] ℂ :=
  (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp Complex.reCLM) -
    (((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v : ℝ) : ℂ)) •
      (Complex.ofRealCLM.comp Complex.imCLM)

lemma decayPhase_apply (n : ℤ) (v : ℝ) (z : ℂ) :
    decayPhase n v z =
      (((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * Complex.I) -
        ((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im : ℝ) : ℂ) := by
  simp only [decayPhase, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma norm_exp_decayPhase (n : ℤ) (v : ℝ) (z : ℂ) :
    ‖Complex.exp (decayPhase n v z)‖ =
      Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im)) := by
  rw [Complex.norm_exp, decayPhase_apply]
  congr 1
  simp

lemma decayPhase_norm_le (n : ℤ) (v : ℝ) :
    ‖decayPhase n v‖ ≤ 4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v := by
  have ha : 0 ≤ 2 * Real.pi * (n.natAbs : ℝ) := by positivity
  have hc : 0 ≤ 2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v := by positivity
  apply (decayPhase n v).opNorm_le_bound (by positivity)
  intro z
  rw [decayPhase_apply]
  calc
    _ ≤ ‖(((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * Complex.I)‖ +
        ‖((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ = (2 * Real.pi * (n.natAbs : ℝ)) * |z.re| +
        (2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) * |z.im| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.cosh_pos v).le, Nat.cast_natAbs, Int.cast_abs, abs_abs]
    _ ≤ (2 * Real.pi * (n.natAbs : ℝ)) * ‖z‖ +
        (2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) * ‖z‖ := by
      gcongr
      · exact Complex.abs_re_le_norm z
      · exact Complex.abs_im_le_norm z
    _ ≤ (4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) * ‖z‖ := by
      have h := mul_le_mul_of_nonneg_left (Real.one_le_cosh v) ha
      nlinarith [norm_nonneg z]

end

end Erdos287.TauCetiPort.Smooth
