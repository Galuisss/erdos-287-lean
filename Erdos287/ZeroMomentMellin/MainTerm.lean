import Erdos287.ZeroMomentMellin.HighFrequency
import Erdos287.SieveModelIntegral

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients KernelIntegrals EulerFactors

def zeroMomentNormalization (k U D : ℕ) (N : ℝ) : ℂ :=
  (preSieveModulus U D : ℂ) * frozenPrimeProduct U D ^ k * (Real.log N : ℂ) ^ k

theorem normalizedZeroMomentMain_eq_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    zeroMomentNormalization k U A.modulus N * (A.zeroMomentMain U (coefficients k h δ N hh hN) : ℂ) =
      ∫ z, frozenPrimeProduct U A.modulus ^ k * normalizedEulerIntegrand A U h δ N z := by
  rw [zeroMomentMain_eq_eulerProduct_integral A U hh hN]
  unfold zeroMomentNormalization
  have hW : (preSieveModulus U A.modulus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (preSieveModulus_pos U A.modulus).ne'
  calc
    _ = (frozenPrimeProduct U A.modulus ^ k * (Real.log N : ℂ) ^ k) *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2 := by
      field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      unfold normalizedEulerIntegrand
      ring

theorem normalizedEuler_sub_pole_eq {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (h δ : ℝ)
    {N : ℝ} (hN : 1 < N) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    frozenPrimeProduct U A.modulus ^ k * normalizedEulerIntegrand A U h δ N z -
        normalizedPoleIntegrand k h δ N z =
      normalizedPoleIntegrand k h δ N z *
        ((∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2) /
          frozenPoleModel U A.modulus N z.1 z.2 - 1) := by
  unfold normalizedEulerIntegrand normalizedPoleIntegrand frozenPoleModel
  field_simp [poleTensor_ne_zero hN z.1 z.2, frozenPrimeProduct_ne_zero U A.modulus]

private theorem low_frequency_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    1000 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 5) ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hpoly : 1000 * k ^ 2 ≤ k ^ 5 := by
    have hk3 : 1000 ≤ k ^ 3 := by
      calc
        1000 = 10 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ k ^ 3 * k ^ 2 := Nat.mul_le_mul_right _ hk3
      _ = _ := by ring
  have hbound : 1000 * k ^ 2 * 2 ^ (k ^ 5) ≤ 2 ^ (k ^ 6) := by
    calc
      _ ≤ 2 ^ (k ^ 5) * 2 ^ (k ^ 5) := Nat.mul_le_mul_right _ (hpoly.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * k ^ 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have hmul := Nat.mul_le_mul_right (k ^ 5) (show 2 ≤ k by omega)
        nlinarith [show k * k ^ 5 = k ^ 6 by ring])
  exact_mod_cast hbound

attribute [local irreducible] sieveDimension M26

theorem normalizedPole_integral {N : ℝ} (hN : 1 < N) :
    (∫ z, normalizedPoleIntegrand sieveDimension sieveKernelH sieveDelta N z) = (sieveSmoothI : ℂ) := by
  have heq : normalizedPoleIntegrand sieveDimension sieveKernelH sieveDelta N =
      fun z ↦ (Real.log N : ℂ) ^ sieveDimension *
        SieveModelIntegral.poleModel sieveDimension N sieveKernelH sieveDelta z := by
    funext z
    unfold normalizedPoleIntegrand kernelDensityPair poleTensor SieveModelIntegral.poleModel
    ring
  rw [heq, integral_const_mul]
  exact SieveModelIntegral.sieve_poleModel_integral hN

/-- Quantitative evaluation of the genuine zero-prime sieve main term at the common threshold. -/
theorem sieve_zeroMomentMain_error_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖zeroMomentNormalization sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      (A.zeroMomentMain (preSieveCutoff sieveDimension)
        (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) : ℂ) - (sieveSmoothI : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
  let k := sieveDimension
  let U := preSieveCutoff k
  let v := Real.log N
  let H := v ^ (1 / 3 : ℝ)
  let B : ℝ := (2 : ℝ) ^ (k ^ 5)
  let P : ℝ := (2 : ℝ) ^ (k ^ 6)
  let E : ℝ := 1000 * (k : ℝ) ^ 2 *
    ((U : ℝ)⁻¹ + (1 + Real.log U + Real.log A.modulus) * v ^ (-(2 / 3 : ℝ)))
  let F : ((Fin k → ℝ) × (Fin k → ℝ)) → ℂ := fun z ↦
    frozenPrimeProduct U A.modulus ^ k * normalizedEulerIntegrand A U sieveKernelH sieveDelta N z
  let G : ((Fin k → ℝ) × (Fin k → ℝ)) → ℂ := normalizedPoleIntegrand k sieveKernelH sieveDelta N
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
  have hF := (normalizedEulerIntegrand_integrable A U sieveKernelH_pos sieveDelta hNone (by linarith)).const_mul
    (frozenPrimeProduct U A.modulus ^ k)
  have hG := normalizedPoleIntegrand_integrable k sieveKernelH_pos sieveDelta hNone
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
      change ‖frozenPrimeProduct U A.modulus ^ k * normalizedEulerIntegrand A U sieveKernelH sieveDelta N z -
        normalizedPoleIntegrand k sieveKernelH sieveDelta N z‖ ≤ _
      rw [normalizedEuler_sub_pole_eq A U _ _ hNone, norm_mul]
      have he := low_frequency_Euler_relative_error_M26 A.modulus_pos hDbound hN z.1 z.2 hs hs'
      calc
        _ ≤ weightedPairNorm k sieveKernelH sieveDelta 1 z * E := mul_le_mul
          (normalizedPoleIntegrand_norm_le k _ _ hNone z) he (norm_nonneg _) (weightedPairNorm_nonneg _ _ _ _ _)
        _ = _ := mul_comm _ _
  have hmajor : Integrable (fun z ↦ E * weightedPairNorm k sieveKernelH sieveDelta 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z) := (hW.const_mul E).add ((hF.norm.add hG.norm).indicator hT)
  have hbound : (∫ z, ‖F z - G z‖) ≤ E * B + 2 * B * v⁻¹ := by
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
      _ ≤ E * B + (B * v⁻¹ + B * v⁻¹) := add_le_add
        (mul_le_mul_of_nonneg_left (sieve_weightedPairNorm_l1_bound 1 (by
          have he : kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta kernelDerivativeOrder; rfl
          omega)) hE)
        (add_le_add (sieve_frozenEuler_highFrequency_bound A U hNone hv) (sieve_normalizedPole_highFrequency_bound hNone hv))
      _ = _ := by ring
  have hlow : 1000 * (k : ℝ) ^ 2 * B ≤ P := low_frequency_coefficient_budget k sieveDimension_ge_26
  have hhigh : 2 * B ≤ P := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 26) sieveDimension_ge_26
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have ht : 2 * B ≤ 1000 * (k : ℝ) ^ 2 * B := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
    exact ht.trans hlow
  have hbudget : E * B + 2 * B * v⁻¹ ≤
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
  have hmain : zeroMomentNormalization k U A.modulus N *
      (A.zeroMomentMain U (sieveCoefficients N hNone) : ℂ) = ∫ z, F z :=
    normalizedZeroMomentMain_eq_integral A U sieveKernelH_pos hNone
  rw [hmain, ← normalizedPole_integral hNone, ← integral_sub hF hG]
  exact (norm_integral_le_integral_norm _).trans (hbound.trans hbudget)

end

end Erdos287.ZeroMomentMellin
