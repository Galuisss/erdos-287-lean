import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.ReciprocalTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem inv_totient_le_tiny_rpow_div_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q : ℕ) (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (3 : ℕ)) :
    (q.totient : ℝ)⁻¹ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (q : ℝ)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht : (q : ℝ) ≤ q.totient * (q.divisors.card : ℝ) := by
    exact_mod_cast (by simpa only [WeightedBV.orderedDivisor_two] using WeightedBV.le_totient_mul_orderedDivisor_two q)
  have hτ : (q.divisors.card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    simpa only [pow_one] using divisor_pow_le_tiny_rpow_M26 hN hq hqN (show 1 ≤ sieveDimension from sieveDimension_pos)
  calc
    _ ≤ (q.divisors.card : ℝ) * (q : ℝ)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ hφ0 hq0).mpr (by simpa only [one_mul, mul_one, mul_comm] using ht)
    _ ≤ _ := mul_le_mul_of_nonneg_right hτ (by positivity)

def actualSplitRootDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r : ℕ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N s aux r then
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1 a‖) /
      (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))).totient
  else 0

theorem actualSplitRootDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r : ℕ) : 0 ≤ actualSplitRootDensityMass A e N hN f s aux r := by
  unfold actualSplitRootDensityMass
  split_ifs <;> positivity

theorem actualSplitRootDensityMass_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (s aux r : ℕ) (hs : 0 < s) (haux : 0 < aux) (hr : 0 < r)
    (hrN : (r : ℝ) ≤ N ^ (3 : ℕ)) (hrsN : ((r * s : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    actualSplitRootDensityMass A e N hN f s aux r ≤
      N ^ (3 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ * (aux.totient : ℝ)⁻¹ := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hφq : (0 : ℝ) < (r * s).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hr hs)
  have hφa : (0 : ℝ) < aux.totient := by exact_mod_cast Nat.totient_pos.mpr haux
  have hqinv := inv_totient_le_tiny_rpow_div_M26 hN (r * s) (Nat.mul_pos hr hs) hrsN
  have hfn := actual_wf_factor_uniform_M26 hN f hf hr hrN
  by_cases h : actualPoissonLabelGood A e N s aux r
  · rw [actualSplitRootDensityMass, dite_eq_left h, retainedRootWFWeight_l1]
    have hmass := actual_retainedRootCoefficient_l1_M26 A _ e hN aux h.1 h.2.1 h.2.2.1
    have hqc : (r * s).Coprime aux := h.2.2.2.2.1.of_dvd_right (dvd_mul_left _ _)
    have hφ := canonicalPrimeModulus_totient_lower A (preSieveCutoff sieveDimension) e (r * s) aux (Nat.mul_pos hr hs) haux hqc
    have hden : (0 : ℝ) < (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))).totient := by
      exact_mod_cast Nat.totient_pos.mpr (canonical_prime_modulus_pos A _ e haux (Nat.mul_pos hr hs))
    have hφR : ((r * s).totient : ℝ) * aux.totient ≤ (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))).totient := by exact_mod_cast hφ
    calc
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) /
          (A.primeSlopes (e (.inl 0)) *
            (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))).totient :=
        div_le_div_of_nonneg_right (mul_le_mul hmass hfn (norm_nonneg _) (by positivity)) hden.le
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) /
          (((r * s).totient : ℝ) * aux.totient) := div_le_div_of_nonneg_left (by positivity) (mul_pos hφq hφa) hφR
      _ = (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
          ((r * s).totient : ℝ)⁻¹ * (aux.totient : ℝ)⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
          (N ^ (1 / (10 : ℝ) ^ 18) * ((r * s : ℕ) : ℝ)⁻¹) * (aux.totient : ℝ)⁻¹ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqinv (by positivity)) (by positivity)
      _ = _ := by
        rw [Nat.cast_mul, mul_inv_rev, ← Real.rpow_add hN0, ← mul_assoc,
          ← mul_assoc, ← Real.rpow_add hN0]
        congr 1 <;> ring
  · rw [actualSplitRootDensityMass, dite_eq_right h]
    positivity

end

end Erdos287.PairPrimeMoment
