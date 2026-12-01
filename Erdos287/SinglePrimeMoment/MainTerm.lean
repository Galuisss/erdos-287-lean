import Erdos287.SinglePrimeMoment.HighFrequency

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory Set Filter BFMCoefficients KernelIntegrals ZeroMomentMellin EulerFactors

def singlePrimeNormalization (k U D : ℕ) (N : ℝ) : ℂ :=
  ((preSieveModulus U D).totient : ℂ) * frozenPrimeProduct U D ^ (k - 1) * (Real.log N : ℂ) ^ (k - 1)

theorem singlePrimeNormalization_mul_log {k : ℕ} (hk : 1 ≤ k) (U D : ℕ) (N : ℝ) :
    singlePrimeNormalization k U D N * (Real.log N : ℂ) = zeroMomentNormalization k U D N := by
  have hφ : ((preSieveModulus U D).totient : ℂ) =
      (preSieveModulus U D : ℂ) * frozenPrimeProduct U D := by
    rw [← frozenPrimeProductR_ofReal, frozenPrimeProductR_totient]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (preSieveModulus_pos U D).ne')]
  unfold singlePrimeNormalization zeroMomentNormalization
  rw [hφ]
  have hk' : k - 1 + 1 = k := by omega
  calc
    _ = (preSieveModulus U D : ℂ) * frozenPrimeProduct U D ^ (k - 1 + 1) * (Real.log N : ℂ) ^ (k - 1 + 1) := by
      rw [pow_succ, pow_succ]
      ring
    _ = _ := by rw [hk']

theorem normalizedSinglePrimeMain_eq_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    singlePrimeNormalization k U A.modulus N * (singlePrimeMain A U (coefficients k h δ N hh hN) i : ℂ) =
      ∫ z, frozenPrimeProduct U A.modulus ^ (k - 1) * normalizedMarkedEulerIntegrand A U i h δ N z := by
  rw [singlePrimeMain_eq_eulerProduct_integral A U i hh hN]
  unfold singlePrimeNormalization
  have hφ : ((preSieveModulus U A.modulus).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (preSieveModulus_pos U A.modulus)).ne'
  calc
    _ = (frozenPrimeProduct U A.modulus ^ (k - 1) * (Real.log N : ℂ) ^ (k - 1)) *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2 := by field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by unfold normalizedMarkedEulerIntegrand; ring

theorem normalizedMarkedEuler_sub_pole_eq {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (h δ : ℝ)
    {N : ℝ} (hN : 1 < N) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    frozenPrimeProduct U A.modulus ^ (k - 1) * normalizedMarkedEulerIntegrand A U i h δ N z -
        normalizedMarkedPoleIntegrand (SieveModelIntegral.oneMarkedEquiv i) h δ N z =
      normalizedMarkedPoleIntegrand (SieveModelIntegral.oneMarkedEquiv i) h δ N z *
        ((∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2) /
          frozenPoleModel U A.modulus N
            (fun j ↦ z.1 (SieveModelIntegral.oneMarkedEquiv i (.inr j)))
            (fun j ↦ z.2 (SieveModelIntegral.oneMarkedEquiv i (.inr j))) - 1) := by
  unfold normalizedMarkedEulerIntegrand normalizedMarkedPoleIntegrand frozenPoleModel
  field_simp [poleTensor_ne_zero hN _ _, frozenPrimeProduct_ne_zero U A.modulus]

private theorem low_frequency_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    1000 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 5) ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hpoly : 1000 * k ^ 2 ≤ k ^ 5 := by
    have hk3 : 1000 ≤ k ^ 3 := (by norm_num : 1000 ≤ 10 ^ 3).trans (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ k ^ 3 * k ^ 2 := Nat.mul_le_mul_right _ hk3
      _ = _ := by ring
  have ht : 1000 * k ^ 2 * 2 ^ (k ^ 5) ≤ 2 ^ (k ^ 6) := by
    calc
      _ ≤ 2 ^ (k ^ 5) * 2 ^ (k ^ 5) := Nat.mul_le_mul_right _ (hpoly.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * k ^ 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have hm := Nat.mul_le_mul_right (k ^ 5) (show 2 ≤ k by omega)
        nlinarith [show k * k ^ 5 = k ^ 6 by ring])
  exact_mod_cast ht

private theorem high_frequency_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    (2 : ℝ) ^ (k ^ 5 + 12 * k) + (2 : ℝ) ^ (k ^ 5) ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hk5 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlin : 12 * k + 1 ≤ k ^ 5 := (by nlinarith : 12 * k + 1 ≤ k ^ 2).trans hk5
  have hpow : k ^ 5 + 12 * k + 1 ≤ k ^ 6 := by
    have hm := Nat.mul_le_mul_right (k ^ 5) (show 2 ≤ k by omega)
    nlinarith [show k * k ^ 5 = k ^ 6 by ring]
  calc
    _ ≤ (2 : ℝ) ^ (k ^ 5 + 12 * k) + (2 : ℝ) ^ (k ^ 5 + 12 * k) := by
      exact add_le_add le_rfl (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_add_right (k ^ 5) (12 * k)))
    _ = (2 : ℝ) ^ (k ^ 5 + 12 * k + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hpow

attribute [local irreducible] sieveDimension M26

theorem normalizedMarkedPole_integral (i : Fin sieveDimension) {N : ℝ} (hN : 1 < N) :
    (∫ z, normalizedMarkedPoleIntegrand (SieveModelIntegral.oneMarkedEquiv i) sieveKernelH sieveDelta N z) =
      (sieveSmoothJ : ℂ) := by
  have heq : normalizedMarkedPoleIntegrand (SieveModelIntegral.oneMarkedEquiv i) sieveKernelH sieveDelta N =
      fun z ↦ (Real.log N : ℂ) ^ (sieveDimension - 1) *
        SieveModelIntegral.markedPoleModel (SieveModelIntegral.oneMarkedEquiv i) N sieveKernelH sieveDelta z := by
    funext z
    unfold normalizedMarkedPoleIntegrand kernelDensityPair poleTensor SieveModelIntegral.markedPoleModel
    ring
  rw [heq, integral_const_mul]
  exact SieveModelIntegral.single_marked_model_integral i hN

theorem markedEuler_low_relative_error_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (s t : Fin sieveDimension → ℝ)
    (hs : ∀ j, |s j| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (ht : ∀ j, |t j| ≤ (Real.log N) ^ (1 / 3 : ℝ)) :
    ‖(∏' p : OutsidePrime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus), markedPrimeFactor N i p s t) /
      frozenPoleModel (preSieveCutoff sieveDimension) A.modulus N
        (fun j ↦ s (SieveModelIntegral.oneMarkedEquiv i (.inr j)))
        (fun j ↦ t (SieveModelIntegral.oneMarkedEquiv i (.inr j))) - 1‖ ≤
      1000 * (sieveDimension : ℝ) ^ 2 * ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
        (1 + Real.log (preSieveCutoff sieveDimension) + Real.log A.modulus) * (Real.log N) ^ (-(2 / 3 : ℝ))) := by
  have hfun : (fun p : OutsidePrime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) ↦ markedPrimeFactor N i p s t) =
      fun p : OutsidePrime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) ↦
        primeLocalFactor p ((p : ℝ) - 1)
          (fun j ↦ mellinShift N (s (SieveModelIntegral.oneMarkedEquiv i (.inr j))))
          (fun j ↦ mellinShift N (t (SieveModelIntegral.oneMarkedEquiv i (.inr j)))) := by
    funext p
    simpa only [SieveModelIntegral.oneMarkedEquiv_marked] using
      markedPrimeFactor_eq_localFactor p.property.1 N (SieveModelIntegral.oneMarkedEquiv i) s t
  rw [hfun]
  exact low_frequency_totientEuler_relative_error_M26 (by have := sieveDimension_ge_26; omega)
    (Nat.sub_le _ _) A.modulus_pos hD hN _ _ (fun j ↦ hs _) (fun j ↦ ht _)

theorem sieve_singlePrimeMain_error_M26 (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖singlePrimeNormalization sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      (singlePrimeMain A (preSieveCutoff sieveDimension)
        (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i : ℂ) - (sieveSmoothJ : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
  let k := sieveDimension
  let U := preSieveCutoff k
  let v := Real.log N
  let H := v ^ (1 / 3 : ℝ)
  let B : ℝ := (2 : ℝ) ^ (k ^ 5)
  let C : ℝ := (2 : ℝ) ^ (k ^ 5 + 12 * k)
  let P : ℝ := (2 : ℝ) ^ (k ^ 6)
  let E : ℝ := 1000 * (k : ℝ) ^ 2 *
    ((U : ℝ)⁻¹ + (1 + Real.log U + Real.log A.modulus) * v ^ (-(2 / 3 : ℝ)))
  let F : ((Fin k → ℝ) × (Fin k → ℝ)) → ℂ := fun z ↦
    frozenPrimeProduct U A.modulus ^ (k - 1) * normalizedMarkedEulerIntegrand A U i sieveKernelH sieveDelta N z
  let G : ((Fin k → ℝ) × (Fin k → ℝ)) → ℂ := normalizedMarkedPoleIntegrand (SieveModelIntegral.oneMarkedEquiv i) sieveKernelH sieveDelta N
  let T := highFrequencySet k H
  have hNone := one_lt_of_M26_quarter_le hN
  have hv : 2 ≤ v := by
    have ht := two_pow_le_log_of_M26_quarter_le (e := 1)
      (by have := threshold_exponent_ge_1024; omega) hN
    simpa only [pow_one] using ht
  have hE : 0 ≤ E := by
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg A.modulus
    dsimp [E]
    positivity
  have hF := (normalizedMarkedEulerIntegrand_integrable A U i sieveKernelH_pos sieveDelta hNone (by linarith)).const_mul
    (frozenPrimeProduct U A.modulus ^ (k - 1))
  have hG := normalizedMarkedPoleIntegrand_integrable (SieveModelIntegral.oneMarkedEquiv i) sieveKernelH_pos sieveDelta hNone
  have hW := weightedPairNorm_integrable k sieveKernelH_pos sieveDelta 1 (by
    have he : kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta kernelDerivativeOrder; rfl
    omega)
  have hT := measurableSet_highFrequencySet k H
  have hpoint : ∀ z, ‖F z - G z‖ ≤ E * weightedPairNorm k sieveKernelH sieveDelta 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z := by
    intro z
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      exact (norm_sub_le _ _).trans (le_add_of_nonneg_left (mul_nonneg hE (weightedPairNorm_nonneg _ _ _ _ _)))
    · have hs : ∀ i, |z.1 i| ≤ H := by
        intro i
        by_contra hi
        exact hz ⟨i, Or.inl (lt_of_not_ge hi)⟩
      have hs' : ∀ i, |z.2 i| ≤ H := by
        intro i
        by_contra hi
        exact hz ⟨i, Or.inr (lt_of_not_ge hi)⟩
      rw [Set.indicator_of_notMem hz, add_zero]
      change ‖frozenPrimeProduct U A.modulus ^ (k - 1) * normalizedMarkedEulerIntegrand A U i sieveKernelH sieveDelta N z -
        normalizedMarkedPoleIntegrand (SieveModelIntegral.oneMarkedEquiv i) sieveKernelH sieveDelta N z‖ ≤ _
      rw [normalizedMarkedEuler_sub_pole_eq A U i _ _ hNone, norm_mul]
      have he := markedEuler_low_relative_error_M26 A hDbound hN i z.1 z.2 hs hs'
      calc
        _ ≤ weightedPairNorm k sieveKernelH sieveDelta 1 z * E := mul_le_mul
          (normalizedMarkedPoleIntegrand_norm_le (SieveModelIntegral.oneMarkedEquiv i) _ _ hNone z) he (norm_nonneg _) (weightedPairNorm_nonneg _ _ _ _ _)
        _ = _ := mul_comm _ _
  have hmajor : Integrable (fun z ↦ E * weightedPairNorm k sieveKernelH sieveDelta 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z) := (hW.const_mul E).add ((hF.norm.add hG.norm).indicator hT)
  have hbound : (∫ z, ‖F z - G z‖) ≤ E * B + (C + B) * v⁻¹ := by
    calc
      _ ≤ ∫ z, E * weightedPairNorm k sieveKernelH sieveDelta 1 z +
          T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z := integral_mono (hF.sub hG).norm hmajor hpoint
      _ = E * (∫ z, weightedPairNorm k sieveKernelH sieveDelta 1 z) +
          ((∫ z in T, ‖F z‖) + ∫ z in T, ‖G z‖) := by
        calc
          _ = (∫ z, E * weightedPairNorm k sieveKernelH sieveDelta 1 z) +
              ∫ z, T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z :=
            integral_add (hW.const_mul E) ((hF.norm.add hG.norm).indicator hT)
          _ = _ := by
            rw [integral_const_mul, integral_indicator hT]
            congr 1
            exact integral_add hF.norm.integrableOn hG.norm.integrableOn
      _ ≤ E * B + (C * v⁻¹ + B * v⁻¹) := add_le_add
        (mul_le_mul_of_nonneg_left (sieve_weightedPairNorm_l1_bound 1 (by
          have he : kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta kernelDerivativeOrder; rfl
          omega)) hE)
        (add_le_add (sieve_frozenMarkedEuler_highFrequency_bound A U i hNone hv) (sieve_normalizedMarkedPole_highFrequency_bound (SieveModelIntegral.oneMarkedEquiv i) hNone hv))
      _ = _ := by ring
  have hlow : 1000 * (k : ℝ) ^ 2 * B ≤ P := low_frequency_coefficient_budget k sieveDimension_ge_26
  have hhigh : C + B ≤ P := high_frequency_coefficient_budget k sieveDimension_ge_26
  have hbudget : E * B + (C + B) * v⁻¹ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
    apply le_trans _ (euler_error_budget_with_bad_primes_M26 hN A.modulus_pos hDbound)
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg A.modulus
    have hloss : 0 ≤ (U : ℝ)⁻¹ + (1 + Real.log U + Real.log A.modulus) * v ^ (-(2 / 3 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hlow hloss
    have h2 := mul_le_mul_of_nonneg_right hhigh (show 0 ≤ v⁻¹ by positivity)
    have h3 : 0 ≤ P * v ^ (-(1 / 3 : ℝ)) := by dsimp [P]; positivity
    dsimp [E, P, k, U, v] at *
    nlinarith
  have hmain : singlePrimeNormalization k U A.modulus N *
      (singlePrimeMain A U (sieveCoefficients N hNone) i : ℂ) = ∫ z, F z :=
    normalizedSinglePrimeMain_eq_integral A U i sieveKernelH_pos hNone
  rw [hmain, ← normalizedMarkedPole_integral i hNone, ← integral_sub hF hG]
  exact (norm_integral_le_integral_norm _).trans (hbound.trans hbudget)

end

end Erdos287.SinglePrimeMoment
