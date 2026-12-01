import Erdos287.SinglePrimeMoment.RetainedArithmetic

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory Filter BFMCoefficients ZeroMomentMellin KernelIntegrals EulerFactors

/-- The complete finite signed density sum after inserting unit marked divisors. -/
def retainedMain {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) : ℝ :=
  ∑ d ∈ lam.support, ∑ f ∈ lam.support, lam d * lam f * retainedPairDensity A U e d f

def retainedMomentIntegrand {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ))
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  kernelDensityPair k h δ z * retainedDirichletTerm A U e N x
    (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))

theorem retainedMomentIntegrand_eq {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) :
    retainedMomentIntegrand A U e h δ N x =
      fun z ↦ (retainedPairDensity A U e x.1 x.2 : ℂ) * retainedPairMellinIntegrand e h δ N x.1 x.2 z := by
  funext z
  unfold retainedMomentIntegrand retainedDirichletTerm retainedPairMellinIntegrand
  ring

theorem retainedMomentIntegrand_integrable {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h : ℝ} (hh : 0 < h) (δ N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) :
    Integrable (retainedMomentIntegrand A U e h δ N x) := by
  rw [retainedMomentIntegrand_eq]
  exact (retainedPairMellinIntegrand_integrable e hh δ N x.1 x.2).const_mul _

theorem retainedMomentIntegrand_integral {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) (x : (Fin n → ℕ) × (Fin n → ℕ)) :
    (∫ z, retainedMomentIntegrand A U e h δ N x z) =
      ((markedCoefficients e (coefficients k h δ N hh hN) x.1 *
        markedCoefficients e (coefficients k h δ N hh hN) x.2 * retainedPairDensity A U e x.1 x.2 : ℝ) : ℂ) := by
  rw [retainedMomentIntegrand_eq, integral_const_mul, ← markedCoefficients_pair_mellin_inverse e hh hN x.1 x.2]
  push_cast
  ring

theorem retainedMomentIntegrand_integral_norm_summable {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h : ℝ} (hh : 0 < h) (δ : ℝ) {N : ℝ} (hN : 1 < N) :
    Summable (fun x : (Fin n → ℕ) × (Fin n → ℕ) ↦ ∫ z, ‖retainedMomentIntegrand A U e h δ N x z‖) := by
  let C := fun x : (Fin n → ℕ) × (Fin n → ℕ) ↦
    ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ * tupleTotientMajorant n (Real.log N)⁻¹ x
  have hC : Summable C := (tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).mul_left _
  have hφ := (kernelDensityPair_integrable k hh δ).norm
  apply (hC.mul_right (∫ z, ‖kernelDensityPair k h δ z‖)).of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro x
  calc
    _ ≤ ∫ z, C x * ‖kernelDensityPair k h δ z‖ := by
      apply integral_mono (retainedMomentIntegrand_integrable A U e hh δ N x).norm (hφ.const_mul _)
      intro z
      change ‖kernelDensityPair k h δ z * retainedDirichletTerm A U e N x _ _‖ ≤ _
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (retainedDirichletTerm_norm_le A U e hN x _ _) (norm_nonneg _)
    _ = C x * ∫ z, ‖kernelDensityPair k h δ z‖ := integral_const_mul _ _

theorem retainedMain_eq_integral_tsum {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (retainedMain A U e (markedCoefficients e (coefficients k h δ N hh hN)) : ℂ) =
      ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
        ∑' x : (Fin n → ℕ) × (Fin n → ℕ), retainedDirichletTerm A U e N x
          (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j))) := by
  let lam := markedCoefficients e (coefficients k h δ N hh hN)
  have hfinite : (∑' x : (Fin n → ℕ) × (Fin n → ℕ), ∫ z, retainedMomentIntegrand A U e h δ N x z) =
      ∑ x ∈ lam.support ×ˢ lam.support, ∫ z, retainedMomentIntegrand A U e h δ N x z := by
    apply tsum_eq_sum
    intro x hx
    rw [retainedMomentIntegrand_integral A U e hh hN x]
    have hx' : x.1 ∉ lam.support ∨ x.2 ∉ lam.support := by
      simpa only [Finset.mem_product, not_and_or] using hx
    rcases hx' with hd | hf
    · have hd' : markedCoefficients e (coefficients k h δ N hh hN) x.1 = 0 :=
        not_not.mp (by simpa only [lam, Finsupp.mem_support_iff] using hd)
      simp only [hd', zero_mul, Complex.ofReal_zero]
    · have hf' : markedCoefficients e (coefficients k h δ N hh hN) x.2 = 0 :=
        not_not.mp (by simpa only [lam, Finsupp.mem_support_iff] using hf)
      simp only [hf', mul_zero, zero_mul, Complex.ofReal_zero]
  calc
    _ = ∑' x : (Fin n → ℕ) × (Fin n → ℕ), ∫ z, retainedMomentIntegrand A U e h δ N x z := by
      rw [hfinite, Finset.sum_product]
      unfold retainedMain
      push_cast
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro f _
      rw [retainedMomentIntegrand_integral A U e hh hN (d, f)]
      push_cast
      rfl
    _ = ∫ z, ∑' x : (Fin n → ℕ) × (Fin n → ℕ), retainedMomentIntegrand A U e h δ N x z :=
      integral_tsum_of_summable_integral_norm (retainedMomentIntegrand_integrable A U e hh δ N)
        (retainedMomentIntegrand_integral_norm_summable A U e hh δ hN)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ tsum_mul_left

theorem retainedMain_eq_eulerProduct_integral {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (retainedMain A U e (markedCoefficients e (coefficients k h δ N hh hN)) : ℂ) =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeLocalFactor p ((p : ℝ) - 1)
            (fun j ↦ mellinShift N (z.1 (e (.inr j)))) (fun j ↦ mellinShift N (z.2 (e (.inr j)))) := by
  rw [retainedMain_eq_integral_tsum A U e hh hN]
  simp_rw [retainedDirichletTerm_tsum_eulerProduct A U e hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by dsimp only; ring

def retainedNormalization (n U D : ℕ) (N : ℝ) : ℂ :=
  ((preSieveModulus U D).totient : ℂ) * frozenPrimeProduct U D ^ n * (Real.log N : ℂ) ^ n

theorem normalizedRetainedMain_eq_integral {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    retainedNormalization n U A.modulus N *
      (retainedMain A U e (markedCoefficients e (coefficients k h δ N hh hN)) : ℂ) =
      ∫ z, frozenPrimeProduct U A.modulus ^ n * retainedEulerIntegrand e U A.modulus h δ N z := by
  rw [retainedMain_eq_eulerProduct_integral A U e hh hN]
  unfold retainedNormalization
  have hφ : ((preSieveModulus U A.modulus).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (preSieveModulus_pos U A.modulus)).ne'
  calc
    _ = (frozenPrimeProduct U A.modulus ^ n * (Real.log N : ℂ) ^ n) *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeLocalFactor p ((p : ℝ) - 1)
            (fun j ↦ mellinShift N (z.1 (e (.inr j)))) (fun j ↦ mellinShift N (z.2 (e (.inr j)))) := by field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by unfold retainedEulerIntegrand; ring

attribute [local irreducible] sieveDimension M26

theorem sieve_retainedMain_error_M26 {m n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) (hn : 1 ≤ n)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖retainedNormalization n (preSieveCutoff sieveDimension) A.modulus N *
      (retainedMain A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) : ℂ) -
        (scaledSmoothMoment sieveDimension sieveDelta m n : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
  rw [show (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) =
      markedCoefficients e (coefficients sieveDimension sieveKernelH sieveDelta N sieveKernelH_pos (one_lt_of_M26_quarter_le hN)) from rfl,
    normalizedRetainedMain_eq_integral A _ e sieveKernelH_pos (one_lt_of_M26_quarter_le hN)]
  exact sieve_retainedEuler_error_M26 e hn A.modulus_pos hD hN

theorem sieve_twoMarkedMain_error_M26 (A : IntegerTemplate sieveDimension)
    (i j : Fin sieveDimension) (hij : i ≠ j) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    let e := SieveModelIntegral.twoMarkedEquiv i j hij
    ‖retainedNormalization (sieveDimension - 2) (preSieveCutoff sieveDimension) A.modulus N *
      (retainedMain A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) : ℂ) -
        (sieveSmoothL : ℂ)‖ ≤ (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) :=
  sieve_retainedMain_error_M26 A (SieveModelIntegral.twoMarkedEquiv i j hij)
    (by have := sieveDimension_ge_26; omega) hD hN

end

end Erdos287.SinglePrimeMoment
