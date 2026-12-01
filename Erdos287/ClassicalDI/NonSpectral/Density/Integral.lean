import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.MarkedCoefficients
import Erdos287.RootDistributionReduction.TotientMain.Arithmetic

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open MeasureTheory Filter BFMCoefficients ZeroMomentMellin Erdos287.SinglePrimeMoment EulerFactors
open Erdos287.PairPrimeMoment.TotientMain

def integrand {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (x : (Fin n → ℕ) × (Fin n → ℕ)) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  Moments145.Analytic.kernelDensityPair k h δ z * dirichletTerm W N x (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))

theorem integrand_eq {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (x : (Fin n → ℕ) × (Fin n → ℕ)) :
    integrand W e h δ N x = fun z ↦ (pairDensity W x.1 x.2 : ℂ) * Moments145.Analytic.SmallJoint.retainedPairMellinIntegrand e h δ N x.1 x.2 z := by
  funext z
  unfold integrand dirichletTerm Moments145.Analytic.SmallJoint.retainedPairMellinIntegrand
  simp only [Moments145.Analytic.Scalar.divisorMellinFactor_eq]
  ring

theorem integrand_integrable {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) : Integrable (integrand W e h δ N x) := by
  rw [integrand_eq]
  exact (Moments145.Analytic.SmallJoint.retainedPairMellinIntegrand_integrable e hh δ N x.1 x.2).const_mul _

theorem integrand_integral {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) (x : (Fin n → ℕ) × (Fin n → ℕ)) :
    (∫ z, integrand W e h δ N x z) =
      ((markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) x.1 * markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) x.2 *
        pairDensity W x.1 x.2 : ℝ) : ℂ) := by
  rw [integrand_eq, integral_const_mul, ← Moments145.Analytic.SmallJoint.markedCoefficients_pair_mellin_inverse e hh hN x.1 x.2]
  push_cast
  ring

theorem integrand_integral_norm_summable {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h : ℝ} (hh : 0 < h) (δ : ℝ) {N : ℝ} (hN : 1 < N) :
    Summable (fun x : (Fin n → ℕ) × (Fin n → ℕ) ↦ ∫ z, ‖integrand W e h δ N x z‖) := by
  let C := fun x : (Fin n → ℕ) × (Fin n → ℕ) ↦ (W.totient : ℝ)⁻¹ * tupleTotientMajorant n (Real.log N)⁻¹ x
  have hC : Summable C := (tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).mul_left _
  have hφ := (Moments145.Analytic.kernelDensityPair_integrable k hh δ).norm
  apply (hC.mul_right (∫ z, ‖Moments145.Analytic.kernelDensityPair k h δ z‖)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro x
  calc
    _ ≤ ∫ z, C x * ‖Moments145.Analytic.kernelDensityPair k h δ z‖ := by
      apply integral_mono (integrand_integrable W e hh δ N x).norm (hφ.const_mul _)
      intro z
      change ‖Moments145.Analytic.kernelDensityPair k h δ z * dirichletTerm W N x _ _‖ ≤ _
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (dirichletTerm_norm_le W hN x _ _) (norm_nonneg _)
    _ = C x * ∫ z, ‖Moments145.Analytic.kernelDensityPair k h δ z‖ := integral_const_mul _ _

theorem finiteMain_eq_integral_tsum {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (finiteMain W (markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN)) : ℂ) =
      ∫ z : (Fin k → ℝ) × (Fin k → ℝ), Moments145.Analytic.kernelDensityPair k h δ z *
        ∑' x : (Fin n → ℕ) × (Fin n → ℕ), dirichletTerm W N x (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j))) := by
  let lam := markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN)
  have hfinite : (∑' x : (Fin n → ℕ) × (Fin n → ℕ), ∫ z, integrand W e h δ N x z) =
      ∑ x ∈ lam.support ×ˢ lam.support, ∫ z, integrand W e h δ N x z := by
    apply tsum_eq_sum
    intro x hx
    rw [integrand_integral W e hh hN x]
    have hx' : x.1 ∉ lam.support ∨ x.2 ∉ lam.support := by simpa only [Finset.mem_product, not_and_or] using hx
    rcases hx' with hd | hf
    · have hd' : markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) x.1 = 0 :=
        not_not.mp (by simpa only [lam, Finsupp.mem_support_iff] using hd)
      simp only [hd', zero_mul, Complex.ofReal_zero]
    · have hf' : markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) x.2 = 0 :=
        not_not.mp (by simpa only [lam, Finsupp.mem_support_iff] using hf)
      simp only [hf', mul_zero, zero_mul, Complex.ofReal_zero]
  calc
    _ = ∑' x : (Fin n → ℕ) × (Fin n → ℕ), ∫ z, integrand W e h δ N x z := by
      rw [hfinite, Finset.sum_product]
      unfold finiteMain
      push_cast
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro f hf
      rw [integrand_integral W e hh hN (d, f)]
      push_cast
      rfl
    _ = ∫ z, ∑' x : (Fin n → ℕ) × (Fin n → ℕ), integrand W e h δ N x z :=
      integral_tsum_of_summable_integral_norm (integrand_integrable W e hh δ N)
        (integrand_integral_norm_summable W e hh δ hN)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ tsum_mul_left

/-- The actual finite BFM totient main for an arbitrary excluded-prime modulus. -/
theorem finiteMain_eq_eulerProduct_integral {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (finiteMain W (markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN)) : ℂ) =
      (W.totient : ℂ)⁻¹ * ∫ z : (Fin k → ℝ) × (Fin k → ℝ), Moments145.Analytic.kernelDensityPair k h δ z *
        ∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
          (fun j ↦ mellinShift N (z.1 (e (.inr j)))) (fun j ↦ mellinShift N (z.2 (e (.inr j)))) := by
  rw [finiteMain_eq_integral_tsum W e hh hN]
  simp_rw [dirichletTerm_tsum_eulerProduct hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by dsimp only; ring


end
end Erdos287.ClassicalDI.NonSpectral.Density
