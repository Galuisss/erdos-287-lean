import Erdos287.ClassicalDI.Moments145.Analytic.Scalar
import Erdos287.ClassicalDI.KernelData.Coefficients.MellinCoefficients
import Erdos287.ZeroMomentMellin.AbsoluteConvergence
import Erdos287.ZeroMoment

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

open Erdos287.ZeroMomentMellin

open MeasureTheory Set Filter KernelData.Coefficients

def kernelDensityPair (k : ℕ) (h δ : ℝ) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  KernelData.Coefficients.kernelMellinDensity k h δ z.1 * KernelData.Coefficients.kernelMellinDensity k h δ z.2

theorem kernelDensityPair_integrable (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    Integrable (kernelDensityPair k h δ) :=
  (KernelData.Coefficients.kernelMellinDensity_integrable k hh δ).mul_prod (KernelData.Coefficients.kernelMellinDensity_integrable k hh δ)

def zeroMomentIntegrand {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (h δ N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  kernelDensityPair k h δ z * crtDirichletTerm A U N x z.1 z.2

theorem zeroMomentIntegrand_integrable {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    Integrable (zeroMomentIntegrand A U h δ N x) := by
  have heq : zeroMomentIntegrand A U h δ N x =
      fun z ↦ (A.divisorPairDensity U x.1 x.2 : ℂ) * KernelData.Coefficients.pairMellinIntegrand k h δ N x.1 x.2 z := by
    funext z
    unfold zeroMomentIntegrand kernelDensityPair crtDirichletTerm KernelData.Coefficients.pairMellinIntegrand KernelData.Coefficients.coefficientMellinIntegrand
    simp only [Scalar.divisorMellinFactor_eq]
    ring
  rw [heq]
  exact (KernelData.Coefficients.pairMellinIntegrand_integrable k hh δ N x.1 x.2).const_mul _

theorem zeroMomentIntegrand_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    (∫ z, zeroMomentIntegrand A U h δ N x z) =
      ((KernelData.Coefficients.coefficient k h δ N x.1 * KernelData.Coefficients.coefficient k h δ N x.2 * A.divisorPairDensity U x.1 x.2 : ℝ) : ℂ) := by
  have heq : zeroMomentIntegrand A U h δ N x =
      fun z ↦ (A.divisorPairDensity U x.1 x.2 : ℂ) * KernelData.Coefficients.pairMellinIntegrand k h δ N x.1 x.2 z := by
    funext z
    unfold zeroMomentIntegrand kernelDensityPair crtDirichletTerm KernelData.Coefficients.pairMellinIntegrand KernelData.Coefficients.coefficientMellinIntegrand
    simp only [Scalar.divisorMellinFactor_eq]
    ring
  rw [heq, integral_const_mul, ← KernelData.Coefficients.coefficient_pair_mellin_inverse k hh δ N x.1 x.2]
  push_cast
  ring

theorem zeroMomentIntegrand_integral_norm_summable {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h : ℝ} (hh : 0 < h) (δ : ℝ) {N : ℝ} (hN : 1 < N) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦
      ∫ z, ‖zeroMomentIntegrand A U h δ N x z‖) := by
  let C : ((Fin k → ℕ) × (Fin k → ℕ)) → ℝ := fun x ↦
    (preSieveModulus U A.modulus : ℝ)⁻¹ * tuplePairMajorant k (Real.log N)⁻¹ x
  have hC : Summable C := (tuplePairMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left _
  have hφ := (kernelDensityPair_integrable k hh δ).norm
  apply (hC.mul_right (∫ z, ‖kernelDensityPair k h δ z‖)).of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro x
  calc
    _ ≤ ∫ z, C x * ‖kernelDensityPair k h δ z‖ := by
      apply integral_mono (zeroMomentIntegrand_integrable A U hh δ N x).norm (hφ.const_mul _)
      intro z
      change ‖kernelDensityPair k h δ z * crtDirichletTerm A U N x z.1 z.2‖ ≤ _
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (crtDirichletTerm_norm_le A U hN x z.1 z.2) (norm_nonneg _)
    _ = C x * ∫ z, ‖kernelDensityPair k h δ z‖ := integral_const_mul _ _

/-- The actual finite BFM main term equals the absolutely convergent complete divisor-pair integral. -/
theorem zeroMomentMain_eq_integral_tsum {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (A.zeroMomentMain U (KernelData.Coefficients.coefficients k h δ N hh hN) : ℂ) =
      ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), crtDirichletTerm A U N x z.1 z.2 := by
  let lam := KernelData.Coefficients.coefficients k h δ N hh hN
  have hfinite : (∑' x : (Fin k → ℕ) × (Fin k → ℕ), ∫ z, zeroMomentIntegrand A U h δ N x z) =
      ∑ x ∈ lam.support ×ˢ lam.support, ∫ z, zeroMomentIntegrand A U h δ N x z := by
    apply tsum_eq_sum
    intro x hx
    rw [zeroMomentIntegrand_integral A U hh δ N x]
    have hx' : x.1 ∉ lam.support ∨ x.2 ∉ lam.support := by
      simpa only [Finset.mem_product, not_and_or] using hx
    rcases hx' with hd | he
    · have hd' : KernelData.Coefficients.coefficient k h δ N x.1 = 0 := by
        simpa only [lam, Finsupp.mem_support_iff, KernelData.Coefficients.coefficients_apply, not_not] using hd
      simp [hd']
    · have he' : KernelData.Coefficients.coefficient k h δ N x.2 = 0 := by
        simpa only [lam, Finsupp.mem_support_iff, KernelData.Coefficients.coefficients_apply, not_not] using he
      simp [he']
  calc
    _ = ∑' x : (Fin k → ℕ) × (Fin k → ℕ), ∫ z, zeroMomentIntegrand A U h δ N x z := by
      rw [hfinite, Finset.sum_product]
      unfold IntegerTemplate.zeroMomentMain
      push_cast
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      simpa only [KernelData.Coefficients.coefficients_apply, Complex.ofReal_mul] using
        (zeroMomentIntegrand_integral A U hh δ N (d, e)).symm
    _ = ∫ z, ∑' x : (Fin k → ℕ) × (Fin k → ℕ), zeroMomentIntegrand A U h δ N x z :=
      integral_tsum_of_summable_integral_norm (zeroMomentIntegrand_integrable A U hh δ N)
        (zeroMomentIntegrand_integral_norm_summable A U hh δ hN)
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      exact tsum_mul_left

end

end Erdos287.ClassicalDI.Moments145.Analytic
