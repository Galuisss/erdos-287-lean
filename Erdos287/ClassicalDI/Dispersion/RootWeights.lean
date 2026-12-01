import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.RootDistributionReduction.CanonicalPoissonBudget

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  blockSize kernelH coefficients SieveModel.markedCoefficients

private theorem dimension_bound_of_power {X e H : ℕ} (hX : X = 2 ^ e) (hE : e + 8 ≤ H) :
    145 * X ≤ 2 ^ H := by
  calc
    _ ≤ 2 ^ 8 * X := Nat.mul_le_mul_right X (by norm_num : 145 ≤ 2 ^ 8)
    _ = 2 ^ (8 + e) := by rw [hX, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem dimension_le_rootOrder : sieveDimension ≤ 2 ^ (10 ^ 18) := by
  rw [ClassicalDI.sieveDimension, groupCount]
  exact dimension_bound_of_power blockSize_eq (by norm_num : 400000000000 + 8 ≤ 10 ^ 18)

theorem abs_markedCoefficients_le_one {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (d : Fin n → ℕ) :
    |SieveModel.markedCoefficients e N hN d| ≤ 1 := by
  unfold SieveModel.markedCoefficients
  rw [SinglePrimeMoment.markedCoefficients_apply]
  exact abs_coefficients_le_one N hN (SinglePrimeMoment.extendDivisor e d)

/-- The original root coefficient is paid by its full L1 mass. -/
theorem retainedRootCoefficient_l1_bound {m n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q : ℕ) (hq : Squarefree q)
    (hcop : q.Coprime (preSieveModulus U A.modulus)) (hqN : (q : ℝ) ≤ N ^ (2 * δ)) :
    (∑ a ∈ retainedAuxiliaryRoots A e q,
      |retainedRootCoefficient A U e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
        q a hcop|) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hNold := Threshold.legacy_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hNold
  have hn : n ≤ sieveDimension := by
    have hh := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hh
    omega
  have hroots := root_count_divisor_power (hn.trans dimension_le_rootOrder) hq.ne_zero
  have hm := retainedRootCoefficient_l1 A U e
    (SieveModel.markedCoefficients e N hN1) q hq hcop (abs_markedCoefficients_le_one e N hN1)
  have hm' : (∑ a ∈ retainedAuxiliaryRoots A e q,
      |retainedRootCoefficient A U e (SieveModel.markedCoefficients e N hN1) q a hcop|) ≤
      (q.divisors.card : ℝ) ^ (10 ^ 18 + 2) := by
    apply hm.trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hroots) (by positivity)
  have hqcube : (q : ℝ) ≤ N ^ (3 : ℕ) := hqN.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [δ])).trans_eq (Real.rpow_natCast N 3))
  have hJ : 10 ^ 18 + 2 ≤ Erdos287.sieveDimension :=
    (by norm_num [rootControlExponent] : 10 ^ 18 + 2 ≤ 2 * rootControlExponent).trans rootControlExponent_bound
  exact hm'.trans (divisor_pow_le_tiny_rpow_M26 hNold (Nat.pos_of_ne_zero hq.ne_zero) hqcube hJ)

theorem retainedRootWFWeight_l1_bound {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (q r : ℕ) (hq : Squarefree q) (hcop : q.Coprime (preSieveModulus U A.modulus))
    (hqN : (q : ℝ) ≤ N ^ (2 * δ)) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a ∈ retainedAuxiliaryRoots A e q,
      ‖retainedRootWFWeight A U e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
        f q r hcop a‖) ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hNold := Threshold.legacy_quarter_le hN
  have hN0 := pos_of_M26_quarter_le hNold
  rw [retainedRootWFWeight_l1]
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul (retainedRootCoefficient_l1_bound A U e hN q hq hcop hqN)
        (actual_wf_factor_uniform_M26 hNold f hf hr hrN) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (pos_of_M26_quarter_le hNold)]
      congr 1
      ring

end

end Erdos287.ClassicalDI.Dispersion
