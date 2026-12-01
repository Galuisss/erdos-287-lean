import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJointMellin

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Filter KernelData.Coefficients ZeroMomentMellin

theorem smallCappedDirichletTerm_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (y : ℕ) {N : ℝ} (hN : 1 < N) (x : (Fin k → ℕ) × (Fin k → ℕ)) (s t : Fin k → ℝ) :
    ‖smallCappedDirichletTerm A U i j y N x s t‖ ≤
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ * tupleTotientMajorant k (Real.log N)⁻¹ x := by
  classical
  unfold smallCappedDirichletTerm
  split_ifs
  · exact primeDirichletTerm_norm_le A U i hN x s t
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (tupleTotientMajorant_nonneg _ _ _)

theorem jointMomentIntegrand_integrable {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (δ N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) : Integrable (jointMomentIntegrand A U e y h δ a N x) := by
  have hi := ((jointCoefficientMellinIntegrand_integrable e (preSieveModulus U A.modulus) y hh ha δ N x.1).mul_prod
    (jointCoefficientMellinIntegrand_integrable e (preSieveModulus U A.modulus) y hh ha δ N x.2)).const_mul
      (primePairDensity A U x.1 x.2 : ℂ)
  apply hi.congr
  exact Filter.Eventually.of_forall fun z ↦ by unfold jointMomentIntegrand; ring

theorem jointMomentIntegrand_integral {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h δ a N : ℝ} (hh : 0 < h) (ha : 0 < a) (hN : 1 < N)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    (∫ z, jointMomentIntegrand A U e y h δ a N x z) =
      ((jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN x.1 *
        jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN x.2 * primePairDensity A U x.1 x.2 : ℝ) : ℂ) := by
  have heq : jointMomentIntegrand A U e y h δ a N x = fun z ↦ (primePairDensity A U x.1 x.2 : ℂ) *
      (jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.1 z.1 *
        jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.2 z.2) := by
    funext z
    unfold jointMomentIntegrand
    ring
  have hprod : (∫ z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ),
      jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.1 z.1 *
        jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.2 z.2) =
      (∫ z, jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.1 z) *
        ∫ z, jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.2 z :=
    integral_prod_mul _ _
  rw [heq, integral_const_mul, hprod,
    ← jointSmallCoefficients_mellin_inverse e _ y hh ha hN x.1,
    ← jointSmallCoefficients_mellin_inverse e _ y hh ha hN x.2]
  push_cast
  ring

theorem jointMomentIntegrand_integral_norm_summable {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (δ : ℝ) {N : ℝ} (hN : 1 < N) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦ ∫ z, ‖jointMomentIntegrand A U e y h δ a N x z‖) := by
  let C := fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦
    ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ * tupleTotientMajorant k (Real.log N)⁻¹ x
  have hC : Summable C := (tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left _
  have hφ := (augmentedKernelDensityPair_integrable k hh ha δ).norm
  apply (hC.mul_right (∫ z, ‖augmentedKernelDensityPair k h δ a z‖)).of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro x
  calc
    _ ≤ ∫ z, C x * ‖augmentedKernelDensityPair k h δ a z‖ := by
      apply integral_mono (jointMomentIntegrand_integrable A U e y hh ha δ N x).norm (hφ.const_mul _)
      intro z
      change ‖jointMomentIntegrand A U e y h δ a N x z‖ ≤ C x * ‖augmentedKernelDensityPair k h δ a z‖
      rw [jointMomentIntegrand_factor, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (smallCappedDirichletTerm_norm_le A U _ _ y hN x _ _) (norm_nonneg _)
    _ = C x * ∫ z, ‖augmentedKernelDensityPair k h δ a z‖ := integral_const_mul _ _

theorem jointSmallCoefficients_markedSupport {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (W y : ℕ) (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    markedSupport (jointSmallCoefficients e W y h δ a N hh ha hN) (e (.inl 0)) =
      (jointSmallCoefficients e W y h δ a N hh ha hN).support := by
  classical
  apply Finset.filter_eq_self.mpr
  intro d hd
  rw [jointSmallCoefficients_support] at hd
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
  exact extendSmallDivisor_first e x

theorem smallJointMain_eq_integral_tsum {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h δ a N : ℝ} (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    (singlePrimeMain A U (jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN) (e (.inl 0)) : ℂ) =
      ∫ z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ), augmentedKernelDensityPair k h δ a z *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), smallCappedDirichletTerm A U (e (.inl 0)) (e (.inl 1)) y N x
          (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2) := by
  let lam := jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN
  have hfinite : (∑' x : (Fin k → ℕ) × (Fin k → ℕ), ∫ z, jointMomentIntegrand A U e y h δ a N x z) =
      ∑ x ∈ lam.support ×ˢ lam.support, ∫ z, jointMomentIntegrand A U e y h δ a N x z := by
    apply tsum_eq_sum
    intro x hx
    rw [jointMomentIntegrand_integral A U e y hh ha hN x]
    have hx' : x.1 ∉ lam.support ∨ x.2 ∉ lam.support := by
      simpa only [Finset.mem_product, not_and_or] using hx
    rcases hx' with hd | hf
    · have hz : jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN x.1 = 0 := Finsupp.notMem_support_iff.mp hd
      simp only [hz, zero_mul, Complex.ofReal_zero]
    · have hz : jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN x.2 = 0 := Finsupp.notMem_support_iff.mp hf
      simp only [hz, mul_zero, zero_mul, Complex.ofReal_zero]
  calc
    _ = ∑' x : (Fin k → ℕ) × (Fin k → ℕ), ∫ z, jointMomentIntegrand A U e y h δ a N x z := by
      rw [hfinite, Finset.sum_product]
      unfold singlePrimeMain
      rw [jointSmallCoefficients_markedSupport]
      push_cast
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro f _
      rw [jointMomentIntegrand_integral A U e y hh ha hN (d, f)]
      push_cast
      rfl
    _ = ∫ z, ∑' x : (Fin k → ℕ) × (Fin k → ℕ), jointMomentIntegrand A U e y h δ a N x z :=
      integral_tsum_of_summable_integral_norm (jointMomentIntegrand_integrable A U e y hh ha δ N)
        (jointMomentIntegrand_integral_norm_summable A U e y hh ha δ hN)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by simp only [jointMomentIntegrand_factor, tsum_mul_left]

/-- The actual small-prime square main term has the complete piecewise-active Euler product. -/
theorem smallJointMain_eq_cappedEuler_integral {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h δ a N : ℝ} (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    (singlePrimeMain A U (jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN) (e (.inl 0)) : ℂ) =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        ∫ z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ), augmentedKernelDensityPair k h δ a z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p
            (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2) := by
  rw [smallJointMain_eq_integral_tsum A U e y hh ha hN]
  simp_rw [smallCappedDirichletTerm_tsum_eulerProduct A U _ _ y hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by dsimp only; ring

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
