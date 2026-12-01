import Erdos287.RootDistributionReduction.CRTModulus
import Erdos287.PairPrimeMoment.FactorableRemainder

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26

theorem actualCoefficient_divisor_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    |actualCoefficient A e N hN L R q| ≤ (q.divisors.card : ℝ) ^ 3 := by
  have hrosser : ∀ m : ℕ, ‖rosserArithmeticCoefficient (largeStagePrimes N) (primeCutoff N) true (largeRosserLevel N) m‖ ≤
      (m.divisors.card : ℝ) ^ 0 := by
    intro m
    rw [rosserArithmeticCoefficient_apply _ (fun _ hp ↦ largeStagePrimes_prime hp), pow_zero,
      Complex.norm_real, Real.norm_eq_abs]
    exact Chen.LinearSieve.abs_rosserCoefficient_le_one _ _ _ _ _
  have ht := norm_convolution_divisorPower
    (rosserArithmeticCoefficient (largeStagePrimes N) (primeCutoff N) true (largeRosserLevel N))
    (smallPrimeCoefficient (smallStageSieve A e N hN L R) N) 0 2 hrosser
    (smallPrimeCoefficient_norm_M26 (smallStageSieve A e N hN L R) hN) q
  change ‖twoStageArithmeticCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N) (primeCutoff N) N q‖ ≤ _ at ht
  rw [← LinearSieve.twoStageCoefficient_ofReal_eq_original _ _ (fun _ hp ↦ largeStagePrimes_prime hp),
    Complex.norm_real, Real.norm_eq_abs] at ht
  exact ht

/-- A divisor-indexed family has at most one index for each divisor of its resulting modulus. -/
theorem divisor_index_fiber_bound (Q : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℝ)
    (hc : ∀ q, |c q| ≤ (q.divisors.card : ℝ) ^ 3)
    (hdiv : ∀ q ∈ Q, q ∣ m q) {r : ℕ} (hr : 0 < r) :
    (∑ q ∈ Q.filter (fun q ↦ m q = r), |c q|) ≤ (r.divisors.card : ℝ) ^ 4 := by
  classical
  let F := Q.filter (fun q ↦ m q = r)
  have hFr : F ⊆ r.divisors := by
    intro q hq
    obtain ⟨hqQ, hqr⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_divisors.mpr ⟨hqr ▸ hdiv q hqQ, hr.ne'⟩
  have hbound : ∀ q ∈ F, |c q| ≤ (r.divisors.card : ℝ) ^ 3 := by
    intro q hq
    have hqd := Nat.dvd_of_mem_divisors (hFr hq)
    have hτ : (q.divisors.card : ℝ) ≤ r.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hr.ne' hqd)
    exact (hc q).trans (pow_le_pow_left₀ (by positivity) hτ 3)
  calc
    _ ≤ ∑ q ∈ F, (r.divisors.card : ℝ) ^ 3 := Finset.sum_le_sum hbound
    _ = (F.card : ℝ) * (r.divisors.card : ℝ) ^ 3 := by simp
    _ ≤ (r.divisors.card : ℝ) * (r.divisors.card : ℝ) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hFr
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
