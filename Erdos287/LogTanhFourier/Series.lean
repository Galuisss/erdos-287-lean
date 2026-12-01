import Erdos287.LogTanhFourier.Exponential
import Erdos287.LogTanhFourier.MittagLeffler

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform Real
open scoped Topology ENNReal FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma integrable_logTanhKernel_complex :
    Integrable (fun x : ℝ => (logTanhKernel x : ℂ)) := integrable_logTanhKernel.ofReal

def logTanhFourierTerm (w : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  Real.fourierChar (-(x * w)) • (logTanhTerm n x : ℂ)

lemma norm_logTanhFourierTerm (w : ℝ) (n : ℕ) (x : ℝ) :
    ‖logTanhFourierTerm w n x‖ = logTanhTerm n x := by
  simp only [logTanhFourierTerm, Circle.norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (logTanhTerm_nonneg n x)]

lemma integrable_logTanhFourierTerm (w : ℝ) (n : ℕ) :
    Integrable (logTanhFourierTerm w n) := by
  refine (integrable_norm_iff ?_).mp ?_
  · unfold logTanhFourierTerm logTanhTerm
    fun_prop
  · simpa only [norm_logTanhFourierTerm] using integrable_logTanhTerm n

lemma integral_logTanhFourierTerm (w : ℝ) (n : ℕ) :
    (∫ x : ℝ, logTanhFourierTerm w n x) = (4 * oddResolvent (2 * Real.pi * w) n : ℝ) := by
  have ha : 0 < 2 * (n : ℝ) + 1 := by positivity
  calc
    _ = ((2 / (2 * (n : ℝ) + 1) : ℝ) : ℂ) *
        𝓕 (fun x : ℝ => (Real.exp (-(2 * (n : ℝ) + 1) * |x|) : ℂ)) w := by
      rw [fourier_real_eq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [logTanhFourierTerm, logTanhTerm, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
      ring
    _ = _ := by
      rw [fourier_exp_neg_abs ha]
      unfold oddResolvent
      have hane : (2 * (n : ℝ) + 1 : ℝ) ≠ 0 := ha.ne'
      have hden : (2 * (n : ℝ) + 1) ^ 2 + (2 * Real.pi * w) ^ 2 ≠ 0 := by positivity
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
      <;> ring

lemma fourier_logTanhKernel_eq_tsum (w : ℝ) :
    𝓕 (fun x : ℝ => (logTanhKernel x : ℂ)) w =
      -((4 * ∑' n : ℕ, oddResolvent (2 * Real.pi * w) n : ℝ) : ℂ) := by
  have hs : Summable (fun n : ℕ => ∫ x : ℝ, ‖logTanhFourierTerm w n x‖) := by
    simpa only [norm_logTanhFourierTerm] using summable_integral_logTanhTerm
  have hi := hasSum_integral_of_summable_integral_norm (integrable_logTanhFourierTerm w) hs
  have hae : (fun x : ℝ => ∑' n : ℕ, logTanhFourierTerm w n x) =ᵐ[volume]
      fun x => -(Real.fourierChar (-(x * w)) • (logTanhKernel x : ℂ)) := by
    filter_upwards [ae_hasSum_logTanhTerm] with x hx
    have hcx := (Complex.ofRealCLM.hasSum hx).mul_left (Real.fourierChar (-(x * w)) : ℂ)
    simpa only [logTanhFourierTerm, Circle.smul_def, Complex.ofRealCLM_apply,
      Complex.ofReal_neg, mul_neg, smul_eq_mul] using hcx.tsum_eq
  rw [integral_congr_ae hae, integral_neg, ← fourier_real_eq] at hi
  simp_rw [integral_logTanhFourierTerm] at hi
  have heq : (∑' n : ℕ, ((4 * oddResolvent (2 * Real.pi * w) n : ℝ) : ℂ)) =
      ((4 * ∑' n : ℕ, oddResolvent (2 * Real.pi * w) n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, tsum_mul_left]
  have h := hi.tsum_eq.symm
  rw [heq] at h
  exact neg_eq_iff_eq_neg.mp h

end
end Erdos287.KuznetsovRadial
