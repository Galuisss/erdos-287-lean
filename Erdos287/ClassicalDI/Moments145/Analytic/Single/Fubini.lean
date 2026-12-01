import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.HighFrequency
import Erdos287.SinglePrimeMoment.AbsoluteConvergence

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Filter KernelData.Coefficients MaynardSieve ZeroMomentMellin

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def primeMomentIntegrand {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (h δ N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  kernelDensityPair k h δ z * primeDirichletTerm A U i N x z.1 z.2

theorem primeMomentIntegrand_integrable {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    Integrable (primeMomentIntegrand A U i h δ N x) := by
  by_cases hi : x.1 i = 1 ∧ x.2 i = 1
  · have heq : primeMomentIntegrand A U i h δ N x =
        fun z ↦ (primePairDensity A U x.1 x.2 : ℂ) * KernelData.Coefficients.pairMellinIntegrand k h δ N x.1 x.2 z := by
      funext z
      simp only [primeMomentIntegrand, primeDirichletTerm, hi, and_self, ite_true, kernelDensityPair,
        KernelData.Coefficients.pairMellinIntegrand, KernelData.Coefficients.coefficientMellinIntegrand,
        Scalar.divisorMellinFactor_eq]
      ring
    rw [heq]
    exact (KernelData.Coefficients.pairMellinIntegrand_integrable k hh δ N x.1 x.2).const_mul _
  · have heq : primeMomentIntegrand A U i h δ N x = (fun _ ↦ (0 : ℂ)) := by
      funext z
      unfold primeMomentIntegrand primeDirichletTerm
      rw [ite_eq_right hi, mul_zero]
    rw [heq]
    exact integrable_zero _ _ _

theorem primeMomentIntegrand_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    (∫ z, primeMomentIntegrand A U i h δ N x z) =
      if x.1 i = 1 ∧ x.2 i = 1 then
        ((KernelData.Coefficients.coefficient k h δ N x.1 * KernelData.Coefficients.coefficient k h δ N x.2 * primePairDensity A U x.1 x.2 : ℝ) : ℂ) else 0 := by
  by_cases hi : x.1 i = 1 ∧ x.2 i = 1
  · have heq : primeMomentIntegrand A U i h δ N x =
        fun z ↦ (primePairDensity A U x.1 x.2 : ℂ) * KernelData.Coefficients.pairMellinIntegrand k h δ N x.1 x.2 z := by
      funext z
      simp only [primeMomentIntegrand, primeDirichletTerm, hi, and_self, ite_true, kernelDensityPair,
        KernelData.Coefficients.pairMellinIntegrand, KernelData.Coefficients.coefficientMellinIntegrand,
        Scalar.divisorMellinFactor_eq]
      ring
    rw [heq, integral_const_mul, ← KernelData.Coefficients.coefficient_pair_mellin_inverse k hh δ N x.1 x.2, ite_eq_left hi]
    push_cast
    ring
  · simp [primeMomentIntegrand, primeDirichletTerm, hi]

theorem primeMomentIntegrand_integral_norm_summable {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h : ℝ} (hh : 0 < h) (δ : ℝ) {N : ℝ} (hN : 1 < N) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦
      ∫ z, ‖primeMomentIntegrand A U i h δ N x z‖) := by
  apply (assemble_injective.summable_iff (f := fun x ↦ ∫ z, ‖primeMomentIntegrand A U i h δ N x z‖) ?_).mp
  · let C := fun a : PrimeDecoration k (preSieveModulus U A.modulus) ↦
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ *
        realDecorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) (v : PrimeState k) ↦
          primeStateMajorant (Real.log N)⁻¹ p v) a
    have hC : Summable C := (primeStateMajorant_products_summable k (preSieveModulus U A.modulus)
      (inv_pos.mpr (Real.log_pos hN))).mul_left _
    have hφ := (kernelDensityPair_integrable k hh δ).norm
    apply (hC.mul_right (∫ z, ‖kernelDensityPair k h δ z‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro a
    calc
      _ ≤ ∫ z, C a * ‖kernelDensityPair k h δ z‖ := by
        apply integral_mono (primeMomentIntegrand_integrable A U i hh δ N (assemble a)).norm (hφ.const_mul _)
        intro z
        change ‖kernelDensityPair k h δ z * primeDirichletTerm A U i N (assemble a) z.1 z.2‖ ≤ _
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (primeDirichletTerm_assemble_norm_le A U i hN a z.1 z.2) (norm_nonneg _)
      _ = C a * ∫ z, ‖kernelDensityPair k h δ z‖ := integral_const_mul _ _
  · intro x hx
    have hz : ∀ s t, primeDirichletTerm A U i N x s t = 0 := by
      intro s t
      by_contra h
      exact hx (primeDirichletTerm_nonzero_range A U i N h)
    simp only [primeMomentIntegrand, hz, mul_zero, norm_zero, integral_zero]

/-- The actual finite signed one-prime main term as the complete Mellin divisor integral. -/
theorem singlePrimeMain_eq_integral_tsum {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (singlePrimeMain A U (KernelData.Coefficients.coefficients k h δ N hh hN) i : ℂ) =
      ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), primeDirichletTerm A U i N x z.1 z.2 := by
  let lam := KernelData.Coefficients.coefficients k h δ N hh hN
  have hfinite : (∑' x : (Fin k → ℕ) × (Fin k → ℕ), ∫ z, primeMomentIntegrand A U i h δ N x z) =
      ∑ x ∈ markedSupport lam i ×ˢ markedSupport lam i, ∫ z, primeMomentIntegrand A U i h δ N x z := by
    apply tsum_eq_sum
    intro x hx
    rw [primeMomentIntegrand_integral A U i hh δ N x]
    split_ifs with hi
    · have hx' : x.1 ∉ lam.support ∨ x.2 ∉ lam.support := by
        simpa only [Finset.mem_product, markedSupport, Finset.mem_filter, hi.1, hi.2, and_true, not_and_or] using hx
      rcases hx' with hd | he
      · have hd' : KernelData.Coefficients.coefficient k h δ N x.1 = 0 := by
          simpa only [lam, Finsupp.mem_support_iff, KernelData.Coefficients.coefficients_apply, not_not] using hd
        simp [hd']
      · have he' : KernelData.Coefficients.coefficient k h δ N x.2 = 0 := by
          simpa only [lam, Finsupp.mem_support_iff, KernelData.Coefficients.coefficients_apply, not_not] using he
        simp [he']
    · rfl
  calc
    _ = ∑' x : (Fin k → ℕ) × (Fin k → ℕ), ∫ z, primeMomentIntegrand A U i h δ N x z := by
      rw [hfinite, Finset.sum_product]
      unfold singlePrimeMain
      push_cast
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [primeMomentIntegrand_integral A U i hh δ N (d, e), ite_eq_left
        ⟨(Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he).2⟩]
      simp only [KernelData.Coefficients.coefficients_apply, Complex.ofReal_mul]
    _ = ∫ z, ∑' x : (Fin k → ℕ) × (Fin k → ℕ), primeMomentIntegrand A U i h δ N x z :=
      integral_tsum_of_summable_integral_norm (primeMomentIntegrand_integrable A U i hh δ N)
        (primeMomentIntegrand_integral_norm_summable A U i hh δ hN)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ tsum_mul_left

end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
