import Erdos287.SpectralProbe.ContinuousLow
import Erdos287.SpectralProbe.CalculusNorm

/-! Actual spectral-measure probe bounds from projected Poincaré vector identities. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare SpectralResolution
open scoped ComplexConjugate

lemma surfaceSpectralProjection_norm_le {N : ℕ} (hN : 0 < N) (B : Set ℝ)
    (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceSpectralProjection hN B hB u‖ ≤ ‖u‖ := by
  have he : ‖surfaceSpectralProjection hN B hB‖ ≤ 1 :=
    IsStarProjection.norm_le _ (surfaceSpectralProjection_isStarProjection hN B hB)
  calc
    _ ≤ ‖surfaceSpectralProjection hN B hB‖ * ‖u‖ := (surfaceSpectralProjection hN B hB).le_opNorm u
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg u)

theorem continuous_unit_high_large_sieve_of_projection {N : ℕ} (hN : 0 < N)
    (M : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) (hM : IsSelfAdjoint M)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hrange : ∀ᵐ r ∂scalarMeasure M hM u,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2)
    (hprobe : complexContinuousCalculus M hM (highAverageProfile M τ) u =
      surfaceSpectralProjection hN B hB
        (chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ)) :
    (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM u) ≤
      1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  calc
    _ ≤ (25 * (1 + τ)) * ‖complexContinuousCalculus M hM (highAverageProfile M τ) u‖ ^ 2 :=
      continuous_high_spectral_bound M hM u hτ hrange
    _ ≤ (25 * (1 + τ)) * ‖chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN B hB _) 2) (by positivity)
    _ ≤ (25 * (1 + τ)) * (14000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := chirpedVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP τ
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 350000 * ((1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (350000 : ℝ) ≤ 1000000) hmass

theorem continuous_low_large_sieve_of_projection {N : ℕ} (hN : 0 < N)
    (M : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) (hM : IsSelfAdjoint M)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hrange : ∀ᵐ r ∂scalarMeasure M hM u, Real.sqrt (r.val - 1 / 4) ≤ 10)
    (hprobe : complexContinuousCalculus M hM (lowAverageProfile M) u =
      surfaceSpectralProjection hN B hB
        (lowVector hN I (fun n => conj (a n)) P hP hn0 hnP)) :
    (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM u) ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hconst : Real.exp 260000 * 2 ≤ Real.exp 300000 := by
    have htwo : (2 : ℝ) ≤ Real.exp 40000 := by linarith [Real.add_one_le_exp (40000 : ℝ)]
    have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_pos 260000).le
    rw [← Real.exp_add] at hm
    norm_num at hm ⊢
    exact hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  calc
    _ ≤ Real.exp 260000 * ‖complexContinuousCalculus M hM (lowAverageProfile M) u‖ ^ 2 :=
      continuous_low_spectral_bound M hM u hrange
    _ ≤ Real.exp 260000 * ‖lowVector hN I (fun n => conj (a n)) P hP hn0 hnP‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN B hB _) 2) (Real.exp_pos _).le
    _ ≤ Real.exp 260000 * (2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := lowVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = (Real.exp 260000 * 2) * ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hconst hmass

end

end Erdos287.SpectralProbe
