import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.SinglePrimeMoment.MarkedIntegral

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory KernelData.Coefficients ZeroMomentMellin

/-- Insert unit divisors at the marked coordinates of the actual original KernelData.Coefficients.coefficient. -/
theorem divisorMellinFactor_extend {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (d : Fin n → ℕ) (s : Fin k → ℝ) :
    KernelData.Coefficients.divisorMellinFactor N (extendDivisor e d) s =
      KernelData.Coefficients.divisorMellinFactor N d (fun j ↦ s (e (.inr j))) := by
  unfold KernelData.Coefficients.divisorMellinFactor
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [extendDivisor_marked, extendDivisor_retained, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, Nat.cast_one, Real.log_one, zero_div, KernelData.Coefficients.mellinExponential, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, mul_one, Finset.prod_const_one, one_mul]

/-- The original KernelData.Coefficients.coefficient density is retained after fixing any marked divisors to `1`. -/
def retainedPairMellinIntegrand {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (d f : Fin n → ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  kernelDensityPair k h δ z * KernelData.Coefficients.divisorMellinFactor N d (fun j ↦ z.1 (e (.inr j))) *
    KernelData.Coefficients.divisorMellinFactor N f (fun j ↦ z.2 (e (.inr j)))

theorem retainedPairMellinIntegrand_eq {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (d f : Fin n → ℕ) : retainedPairMellinIntegrand e h δ N d f =
      KernelData.Coefficients.pairMellinIntegrand k h δ N (extendDivisor e d) (extendDivisor e f) := by
  funext z
  simp only [retainedPairMellinIntegrand, KernelData.Coefficients.pairMellinIntegrand, KernelData.Coefficients.coefficientMellinIntegrand,
    divisorMellinFactor_extend, kernelDensityPair]
  ring

theorem retainedPairMellinIntegrand_integrable {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (d f : Fin n → ℕ) :
    Integrable (retainedPairMellinIntegrand e h δ N d f) := by
  rw [retainedPairMellinIntegrand_eq]
  exact KernelData.Coefficients.pairMellinIntegrand_integrable k hh δ N _ _

theorem markedCoefficients_pair_mellin_inverse {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) (d f : Fin n → ℕ) :
    ((markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) d *
      markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) f : ℝ) : ℂ) =
        ∫ z, retainedPairMellinIntegrand e h δ N d f z := by
  rw [markedCoefficients_apply, markedCoefficients_apply, retainedPairMellinIntegrand_eq]
  simpa only [KernelData.Coefficients.coefficients_apply] using KernelData.Coefficients.coefficient_pair_mellin_inverse k hh δ N (extendDivisor e d) (extendDivisor e f)


end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
