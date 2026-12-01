import Erdos287.RootDistributionReduction.ModerateTypeI.ReciprocalBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.SourceWF

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem canonicalPrimeModulus_totient_lower {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (q aux : ℕ) (hq : 0 < q) (haux : 0 < aux)
    (hcop : q.Coprime aux) : q.totient * aux.totient ≤
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)).totient := by
  have hQ := canonical_prime_modulus_pos A U e haux hq
  have hd : q * aux ∣ A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q) :=
    ⟨A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus, by ring⟩
  simpa only [Nat.totient_mul hcop] using
    Nat.le_of_dvd (Nat.totient_pos.mpr hQ) (Nat.totient_dvd_of_dvd hd)

attribute [local irreducible] sieveDimension M26

def actualRootDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (q aux : ℕ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1 a‖) /
      (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)).totient
  else 0

theorem actualRootDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (q aux : ℕ) :
    0 ≤ actualRootDensityMass A e N hN f q aux := by
  unfold actualRootDensityMass
  split_ifs <;> positivity

theorem actualRootDensityMass_bound_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (q aux : ℕ) (hq : 0 < q) (haux : 0 < aux) :
    actualRootDensityMass A e N hN f q aux ≤ N ^ (1 / (10 : ℝ) ^ 18) *
      ((q.divisors.card : ℝ) ^ H / q.totient) * (1 / (aux.totient : ℝ)) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφa : (0 : ℝ) < aux.totient := by exact_mod_cast Nat.totient_pos.mpr haux
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · rw [actualRootDensityMass, dite_eq_left h, retainedRootWFWeight_l1]
    have hmass := actual_retainedRootCoefficient_l1_M26 A _ e hN aux h.1 h.2.1 h.2.2.1
    have hqcop : q.Coprime aux := Nat.Coprime.of_dvd_right
      (dvd_mul_left aux (preSieveModulus (preSieveCutoff sieveDimension) A.modulus))
        (by simpa only [mul_one] using h.2.2.2.2.1)
    have hφ := canonicalPrimeModulus_totient_lower A (preSieveCutoff sieveDimension) e q aux hq haux hqcop
    have hden : (0 : ℝ) < (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)).totient := by
      exact_mod_cast Nat.totient_pos.mpr (canonical_prime_modulus_pos A _ e haux hq)
    have hφR : (q.totient : ℝ) * aux.totient ≤ (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)).totient := by exact_mod_cast hφ
    calc
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * (q.divisors.card : ℝ) ^ H) /
          (A.primeSlopes (e (.inl 0)) *
            (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)).totient := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul hmass ((squarefreeArithmeticFactor_norm f q).trans (hf q)) (norm_nonneg _) (by positivity)
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * (q.divisors.card : ℝ) ^ H) /
          ((q.totient : ℝ) * aux.totient) := div_le_div_of_nonneg_left (by positivity)
        (mul_pos hφq hφa) hφR
      _ = _ := by field_simp
  · rw [actualRootDensityMass, dite_eq_right h]
    positivity

/-- The density is paid by the two actual reciprocal totient sums. -/
theorem actualRootDensityMass_sum_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (hH : H + 1 ≤ 3000000000000000000) :
    (∑ q ∈ typeIWFCarrier N, ∑ aux ∈ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      actualRootDensityMass A e N hN f q aux) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let Q := typeIWFCarrier N
  let T := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support
  have hQ : Q ⊆ Icc 1 ⌊N⌋₊ := by
    intro q hq
    have hh := typeIWFCarrier_bounds hN0 hq
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor (hh.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (27 / 50 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N)))⟩
  have hT : T ⊆ Icc 1 ⌊N⌋₊ := by
    intro aux ha
    have hh := retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) ha
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor (hh.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta] : 2 * sieveDelta ≤ (1 : ℝ))).trans_eq (Real.rpow_one N)))⟩
  have hqsum : (∑ q ∈ Q, (q.divisors.card : ℝ) ^ H / q.totient) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ ↦ by positivity)).trans
      (reciprocal_divisor_totient_budget_M26 hN hH ⌊N⌋₊ (Nat.floor_le hN0.le))
  have hasum : (∑ aux ∈ T, 1 / (aux.totient : ℝ)) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hh := reciprocal_divisor_totient_budget_M26 hN (H := 0)
      (by norm_num : 0 + 1 ≤ 3000000000000000000) ⌊N⌋₊ (Nat.floor_le hN0.le)
    simp only [pow_zero] at hh
    exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ ↦ by positivity)).trans hh
  calc
    _ ≤ ∑ q ∈ Q, ∑ aux ∈ T, N ^ (1 / (10 : ℝ) ^ 18) *
        ((q.divisors.card : ℝ) ^ H / q.totient) * (1 / (aux.totient : ℝ)) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro aux ha
      exact actualRootDensityMass_bound_M26 A e hN f hf q aux
        (typeIWFCarrier_bounds hN0 hq).1 (retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) ha).1
    _ = N ^ (1 / (10 : ℝ) ^ 18) * (∑ q ∈ Q, (q.divisors.card : ℝ) ^ H / q.totient) *
        (∑ aux ∈ T, 1 / (aux.totient : ℝ)) := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
