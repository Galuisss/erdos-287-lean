import Erdos287.SinglePrimeMoment.SmallJointLowFrequency

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory Set Filter BFMCoefficients ZeroMomentMellin KernelIntegrals EulerFactors

theorem expandedSmallFrequency_low {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    {H : ℝ} (hH : 0 ≤ H) {z : (Fin k → ℝ) × ℝ}
    (hs : ∀ i, |z.1 i| ≤ H) (hu : |z.2| ≤ H) : ∀ i, |expandedSmallFrequency e z i| ≤ H := by
  intro i
  obtain ⟨r, rfl⟩ := e.surjective i
  cases r with
  | inl b =>
    fin_cases b
    · simpa [expandedSmallFrequency] using hH
    · simpa [expandedSmallFrequency] using hu
  | inr r => simpa only [expandedSmallFrequency_retained] using hs (e (.inr r))

theorem normalizedSmallJointEuler_sub_pole_eq {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) (h δ a : ℝ) {N : ℝ} (hN : 1 < N)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :
    normalizedSmallJointEulerIntegrand A U e y h δ a N z - augmentedPoleIntegrand e h δ a N z =
      augmentedPoleIntegrand e h δ a N z *
        ((∏' p : OutsidePrime (preSieveModulus U A.modulus), markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p
          (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2)) /
          ((Mertens.preSievedPrimeProduct y (preSieveModulus U A.modulus) : ℂ) *
            frozenPoleModel U A.modulus N (fun r ↦ z.1.1 (e (.inr r))) (fun r ↦ z.2.1 (e (.inr r)))) - 1) := by
  have hP : (Mertens.preSievedPrimeProduct y (preSieveModulus U A.modulus) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (preSievedPrimeProduct_pos y _).ne'
  unfold normalizedSmallJointEulerIntegrand smallJointScalar augmentedPoleIntegrand
    normalizedMarkedPoleIntegrand augmentedKernelDensityPair augmentedKernelDensity kernelDensityPair frozenPoleModel
  field_simp [hP, poleTensor_ne_zero hN _ _, frozenPrimeProduct_ne_zero U A.modulus]

theorem smallJoint_highFrequency_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3 + 12 * k + 4) + (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3) ≤
      (2 : ℝ) ^ (k ^ 6) := by
  have hk25 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hk35 : k ^ 3 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlin : 12 * k + 5 ≤ k ^ 5 := (by nlinarith : 12 * k + 5 ≤ k ^ 2).trans hk25
  have hexp : k ^ 5 + 2 * k ^ 3 + 12 * k + 4 + 1 ≤ k ^ 6 := by
    have hm := Nat.mul_le_mul_right (k ^ 5) (show 4 ≤ k by omega)
    nlinarith [show k * k ^ 5 = k ^ 6 by ring]
  calc
    _ ≤ (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3 + 12 * k + 4) + (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3 + 12 * k + 4) :=
      add_le_add le_rfl (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3 + 12 * k + 4 + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hexp

attribute [local irreducible] sieveDimension M26

/-- The complete actual small-prime-square Euler integral equals the two-marked physical model. -/
theorem sieve_smallJointEuler_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hn : 1 ≤ n)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖(∫ z, normalizedSmallJointEulerIntegrand A (preSieveCutoff sieveDimension) e (rhoPrimeCutoff N)
      sieveKernelH sieveDelta (sieveDelta ^ 2) N z) - (scaledSmoothMoment sieveDimension sieveDelta 2 n : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
  let k := sieveDimension
  let U := preSieveCutoff k
  let v := Real.log N
  let H := v ^ (1 / 3 : ℝ)
  let B : ℝ := (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3)
  let C : ℝ := (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3 + 12 * k + 4)
  let P : ℝ := (2 : ℝ) ^ (k ^ 6)
  let E : ℝ := 10000 * (k : ℝ) ^ 2 *
    ((U : ℝ)⁻¹ + (1 + Real.log U + Real.log A.modulus) * v ^ (-(2 / 3 : ℝ)) + v ^ (-(1 / 3 : ℝ)))
  let F := normalizedSmallJointEulerIntegrand A U e (rhoPrimeCutoff N) sieveKernelH sieveDelta (sieveDelta ^ 2) N
  let G := augmentedPoleIntegrand e sieveKernelH sieveDelta (sieveDelta ^ 2) N
  let T := augmentedHighFrequencySet k H
  have hNone := one_lt_of_M26_quarter_le hN
  have ha : 0 < sieveDelta ^ 2 := by norm_num [sieveDelta]
  have hv : 2 ≤ v := by
    have hh := two_pow_le_log_of_M26_quarter_le (e := 1)
      (by have := threshold_exponent_ge_1024; omega) hN
    simpa only [pow_one] using hh
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hE : 0 ≤ E := by
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg A.modulus
    dsimp [E]
    positivity
  have hF := normalizedSmallJointEulerIntegrand_integrable A U e _ sieveKernelH_pos ha sieveDelta hNone (by linarith)
    (smallPrimeProduct_inv_bound_M26 A hN)
  have hG := augmentedPoleIntegrand_integrable e sieveKernelH_pos ha sieveDelta hNone
  have hr : 1 + 2 ≤ kernelDerivativeOrder + 1 := by
    have hm : kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta kernelDerivativeOrder; rfl
    omega
  have hW := augmentedWeightedPairNorm_integrable k sieveKernelH_pos ha sieveDelta 1 hr
  have hT := measurableSet_augmentedHighFrequencySet k H
  have hpoint : ∀ z, ‖F z - G z‖ ≤ E * augmentedWeightedPairNorm k sieveKernelH sieveDelta (sieveDelta ^ 2) 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z := by
    intro z
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      exact (norm_sub_le _ _).trans (le_add_of_nonneg_left (mul_nonneg hE (augmentedWeightedPairNorm_nonneg _ _ _ _ _ _)))
    · have hs : ∀ i, |z.1.1 i| ≤ H := by
        intro i
        by_contra hi
        exact hz (Or.inl ⟨i, Or.inl (lt_of_not_ge hi)⟩)
      have ht : ∀ i, |z.2.1 i| ≤ H := by
        intro i
        by_contra hi
        exact hz (Or.inl ⟨i, Or.inr (lt_of_not_ge hi)⟩)
      have hu : |z.1.2| ≤ H := by by_contra hi; exact hz (Or.inr (Or.inl (lt_of_not_ge hi)))
      have hw : |z.2.2| ≤ H := by by_contra hi; exact hz (Or.inr (Or.inr (lt_of_not_ge hi)))
      have he := smallJoint_lowFrequency_relative_error_M26 e hn A.modulus_pos hDbound hN
        (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2)
        (expandedSmallFrequency_low e hH hs hu) (expandedSmallFrequency_low e hH ht hw)
      simp only [expandedSmallFrequency_retained] at he
      rw [Set.indicator_of_notMem hz, add_zero]
      change ‖normalizedSmallJointEulerIntegrand A U e (rhoPrimeCutoff N) _ _ _ N z - augmentedPoleIntegrand e _ _ _ N z‖ ≤ _
      rw [normalizedSmallJointEuler_sub_pole_eq A U e _ _ _ _ hNone, norm_mul]
      calc
        _ ≤ augmentedWeightedPairNorm k sieveKernelH sieveDelta (sieveDelta ^ 2) 1 z * E :=
          mul_le_mul (augmentedPoleIntegrand_norm_le e _ _ _ hNone z) he (norm_nonneg _)
            (augmentedWeightedPairNorm_nonneg _ _ _ _ _ _)
        _ = _ := mul_comm _ _
  have hmajor : Integrable (fun z ↦ E * augmentedWeightedPairNorm k sieveKernelH sieveDelta (sieveDelta ^ 2) 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z) := (hW.const_mul E).add ((hF.norm.add hG.norm).indicator hT)
  have hbound : (∫ z, ‖F z - G z‖) ≤ E * B + (C + B) * v⁻¹ := by
    calc
      _ ≤ ∫ z, E * augmentedWeightedPairNorm k sieveKernelH sieveDelta (sieveDelta ^ 2) 1 z +
          T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z := integral_mono (hF.sub hG).norm hmajor hpoint
      _ = E * (∫ z, augmentedWeightedPairNorm k sieveKernelH sieveDelta (sieveDelta ^ 2) 1 z) +
          ((∫ z in T, ‖F z‖) + ∫ z in T, ‖G z‖) := by
        calc
          _ = (∫ z, E * augmentedWeightedPairNorm k sieveKernelH sieveDelta (sieveDelta ^ 2) 1 z) +
              ∫ z, T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z :=
            integral_add (hW.const_mul E) ((hF.norm.add hG.norm).indicator hT)
          _ = _ := by
            rw [integral_const_mul, integral_indicator hT]
            congr 1
            exact integral_add hF.norm.integrableOn hG.norm.integrableOn
      _ ≤ E * B + (C * v⁻¹ + B * v⁻¹) := add_le_add
        (mul_le_mul_of_nonneg_left (sieve_augmentedWeightedPairNorm_l1_bound 1 hr) hE)
        (add_le_add (sieve_smallJoint_highFrequency_bound A e hN) (sieve_augmentedPole_highFrequency_bound e hNone hv))
      _ = _ := by ring
  have hlow : 10000 * (k : ℝ) ^ 2 * B ≤ P := restore_coefficient_budget k sieveDimension_ge_26
  have hhigh : C + B ≤ P := smallJoint_highFrequency_coefficient_budget k sieveDimension_ge_26
  have hbudget : E * B + (C + B) * v⁻¹ ≤
      (1 / 10000000000 : ℝ) / (k : ℝ) ^ (4 * k) := by
    apply le_trans _ (euler_error_budget_with_bad_primes_M26 hN A.modulus_pos hDbound)
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg A.modulus
    have hloss : 0 ≤ (U : ℝ)⁻¹ + (1 + Real.log U + Real.log A.modulus) * v ^ (-(2 / 3 : ℝ)) + v ^ (-(1 / 3 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hlow hloss
    have h2 := mul_le_mul_of_nonneg_right hhigh (show 0 ≤ v⁻¹ by positivity)
    dsimp [E, P, k, U, v] at *
    nlinarith only [h1, h2]
  rw [← sieve_augmentedPole_integral e hNone, ← integral_sub hF hG]
  exact (norm_integral_le_integral_norm _).trans (hbound.trans hbudget)

theorem sieve_smallJointMain_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hn : 1 ≤ n)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖smallJointNormalization n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N *
      (singlePrimeMain A (preSieveCutoff sieveDimension)
        (jointSmallCoefficients e (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) (rhoPrimeCutoff N)
          sieveKernelH sieveDelta (sieveDelta ^ 2) N sieveKernelH_pos (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN))
        (e (.inl 0)) : ℂ) - (scaledSmoothMoment sieveDimension sieveDelta 2 n : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
  rw [normalizedSmallJointMain_eq_integral A _ e _ sieveKernelH_pos (by norm_num [sieveDelta])]
  exact sieve_smallJointEuler_error_M26 A e hn hDbound hN

end

end Erdos287.SinglePrimeMoment
