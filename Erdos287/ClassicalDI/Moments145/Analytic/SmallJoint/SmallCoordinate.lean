import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.MarkedCoefficients
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.SinglePrimeMoment.RetainedMain
import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrimeBudget

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory KernelData.Coefficients ZeroMomentMellin

/-- The arithmetic part of the actual small-prime KernelData.Coefficients.coefficient, including its prime support. -/
def smallPrimeDivisorFactor (W y : ℕ) (N : ℝ) (d : ℕ) (s : ℝ) : ℂ := by
  classical
  exact if d.Coprime W ∧ ∀ p ∈ d.primeFactors, p ≤ y then oneDivisorFactor N d s else 0

def smallPrimeCoefficientMellinIntegrand (W y : ℕ) (a N : ℝ) (d : ℕ) (s : ℝ) : ℂ :=
  KernelData.Coefficients.smallPrimeMellinDensity a s * smallPrimeDivisorFactor W y N d s

theorem smallPrimeCoefficientMellinIntegrand_integrable (W y : ℕ) {a : ℝ} (ha : 0 < a) (N : ℝ) (d : ℕ) :
    Integrable (smallPrimeCoefficientMellinIntegrand W y a N d) := by
  classical
  unfold smallPrimeCoefficientMellinIntegrand smallPrimeDivisorFactor
  split_ifs
  · have heq : (fun s ↦ KernelData.Coefficients.smallPrimeMellinDensity a s * oneDivisorFactor N d s) =
        fun s ↦ (ArithmeticFunction.moebius d : ℂ) *
          (KernelData.Coefficients.smallPrimeMellinDensity a s * KernelData.Coefficients.mellinExponential (Real.log d / Real.log N) s) := by
      funext s
      unfold oneDivisorFactor
      simp only [← Scalar.mellinExponential_eq]
      ring
    rw [heq]
    exact (KernelData.Coefficients.smallPrimeMellinIntegrand_integrable ha _).const_mul _
  · simp only [mul_zero]
    change Integrable (0 : ℝ → ℂ)
    exact integrable_zero _ _ _

theorem smallPrimeCoefficient_mellin_inverse (W y : ℕ) {a : ℝ} (ha : 0 < a) (N : ℝ) (d : ℕ) :
    (KernelData.Coefficients.smallPrimeCoefficient W y a N d : ℂ) = ∫ s, smallPrimeCoefficientMellinIntegrand W y a N d s := by
  classical
  unfold KernelData.Coefficients.smallPrimeCoefficient smallPrimeCoefficientMellinIntegrand smallPrimeDivisorFactor
  split_ifs
  · rw [Complex.ofReal_mul, KernelData.Coefficients.smallPrimeProfile_mellin_inverse ha, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s ↦ by
      simp only [Complex.ofReal_intCast, oneDivisorFactor, ← Scalar.mellinExponential_eq]
      ring
  · simp only [Complex.ofReal_zero, mul_zero, integral_zero]

/-- Actual BFM KernelData.Coefficients.coefficients with marked unit divisors, multiplied by the smooth small-prime KernelData.Coefficients.coefficient. -/
def markedSmallCoefficients {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) : ((Fin n → ℕ) × ℕ) →₀ ℝ := by
  classical
  let lam := markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN)
  let rho := KernelData.Coefficients.smallPrimeCoefficients W y a N ha hN
  exact Finsupp.onFinset (lam.support ×ˢ rho.support) (fun x ↦ lam x.1 * rho x.2) (by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hx).1,
      Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hx).2⟩)

@[simp] theorem markedSmallCoefficients_apply {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (x : (Fin n → ℕ) × ℕ) :
    markedSmallCoefficients e W y h δ a N hh ha hN x =
      markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) x.1 * KernelData.Coefficients.smallPrimeCoefficient W y a N x.2 := rfl

def markedSmallMellinIntegrand {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (x : (Fin n → ℕ) × ℕ) (z : (Fin k → ℝ) × ℝ) : ℂ :=
  KernelData.Coefficients.coefficientMellinIntegrand k h δ N (extendDivisor e x.1) z.1 *
    smallPrimeCoefficientMellinIntegrand W y a N x.2 z.2

theorem markedSmallMellinIntegrand_integrable {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ N : ℝ) (x : (Fin n → ℕ) × ℕ) :
    Integrable (markedSmallMellinIntegrand e W y h δ a N x) :=
  (KernelData.Coefficients.coefficientMellinIntegrand_integrable k hh δ N (extendDivisor e x.1)).mul_prod
    (smallPrimeCoefficientMellinIntegrand_integrable W y ha N x.2)

theorem markedSmallCoefficients_mellin_inverse {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    {h δ a N : ℝ} (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (x : (Fin n → ℕ) × ℕ) :
    (markedSmallCoefficients e W y h δ a N hh ha hN x : ℂ) =
      ∫ z, markedSmallMellinIntegrand e W y h δ a N x z := by
  rw [markedSmallCoefficients_apply, Complex.ofReal_mul, markedCoefficients_apply, KernelData.Coefficients.coefficients_apply,
    KernelData.Coefficients.coefficient_mellin_inverse k hh δ N (extendDivisor e x.1), smallPrimeCoefficient_mellin_inverse W y ha N x.2]
  exact (integral_prod_mul _ _).symm


attribute [local irreducible] sieveDimension

theorem abs_sieve_markedSmallCoefficients_le_one {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) (W y : ℕ) (N : ℝ) (hN : 1 < N)
    (x : (Fin n → ℕ) × ℕ) :
    |markedSmallCoefficients e W y KernelData.kernelH δ (δ ^ 2) N KernelData.kernelH_pos
      (by norm_num [δ]) hN x| ≤ 1 := by
  rw [markedSmallCoefficients_apply, abs_mul]
  exact (mul_le_mul (KernelData.abs_coefficients_le_one N hN (extendDivisor e x.1))
    (KernelData.Coefficients.abs_smallPrimeCoefficient_le_one W y _ N x.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
