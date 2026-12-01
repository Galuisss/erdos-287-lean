import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.DensityMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem actual_auxiliary_inv_totient_sum_M26 {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      (aux.totient : ℝ)⁻¹) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hsub : retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support ⊆ Icc 1 ⌊N⌋₊ := by
    intro aux ha
    have hh := retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) ha
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor (hh.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta] : 2 * sieveDelta ≤ (1 : ℝ))).trans_eq (Real.rpow_one N)))⟩
  have hh := reciprocal_divisor_totient_budget_M26 hN (H := 0)
    (by norm_num : 0 + 1 ≤ 3000000000000000000) ⌊N⌋₊ (Nat.floor_le hN0.le)
  simp only [pow_zero, one_div] at hh
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
  simpa only [one_div] using hh

theorem actualSplitRootDensityMass_aux_mean_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hrN : (r : ℝ) ≤ N ^ (3 : ℕ)) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ)) (hrsN : ((r * s : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖squarefreeArithmeticFactor g s‖ *
      (∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        actualSplitRootDensityMass A e N hN f s aux r) ≤
      N ^ (5 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ := by
  have hN0 := pos_of_M26_quarter_le hN
  have hsum : (∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      actualSplitRootDensityMass A e N hN f s aux r) ≤
      N ^ (3 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ * N ^ (1 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          N ^ (3 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ * (aux.totient : ℝ)⁻¹ := by
        exact sum_le_sum fun aux ha ↦ actualSplitRootDensityMass_bound_M26 A e hN f hf s aux r hs
          (retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) ha).1 hr hrN hrsN
      _ = (N ^ (3 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹) *
          ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
            (aux.totient : ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (actual_auxiliary_inv_totient_sum_M26 e hN) (by positivity)
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) *
        (N ^ (3 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ * N ^ (1 / (10 : ℝ) ^ 18)) :=
      mul_le_mul (actual_wf_factor_uniform_M26 hN g hg hs hsN) hsum
        (sum_nonneg fun _ _ ↦ actualSplitRootDensityMass_nonneg A e N hN f s _ r) (by positivity)
    _ = (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
        (r : ℝ)⁻¹ * (s : ℝ)⁻¹ := by ring
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 2; ring

def wfCommonDivisorDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (R S K D : ℕ) : ℝ :=
  ∑ d ∈ Ioc K D, ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then
    ‖squarefreeArithmeticFactor g s‖ *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        actualSplitRootDensityMass A e N hN f s aux r else 0

theorem actual_wfCommonDivisorDensityMass_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R S K D : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hRS : ((R * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hK : 0 < K) :
    wfCommonDivisorDensityMass A e N hN f g R S K D ≤ N ^ (7 / (10 : ℝ) ^ 18) / K := by
  have hN0 := pos_of_M26_quarter_le hN
  calc
    _ ≤ N ^ (5 / (10 : ℝ) ^ 18) *
        ∑ d ∈ Ioc K D, ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S,
          if d ∣ r ∧ d ∣ s then (r : ℝ)⁻¹ * (s : ℝ)⁻¹ else 0 := by
      simp only [wfCommonDivisorDensityMass, mul_sum]
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro s hs
      by_cases hdiv : d ∣ r ∧ d ∣ s
      · rw [ite_eq_left hdiv, ite_eq_left hdiv]
        have hrN := (show (r : ℝ) ≤ R by exact_mod_cast (mem_Icc.mp hr).2).trans hR
        have hsN := (show (s : ℝ) ≤ S by exact_mod_cast (mem_Icc.mp hs).2).trans hS
        have hrsN := (show ((r * s : ℕ) : ℝ) ≤ (R * S : ℕ) by
          exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2).trans hRS
        simpa only [mul_assoc, mul_sum] using actualSplitRootDensityMass_aux_mean_M26 A e hN f g hf hg r s
          (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 hrN hsN hrsN
      · rw [ite_eq_right hdiv, ite_eq_right hdiv, mul_zero]
    _ ≤ N ^ (5 / (10 : ℝ) ^ 18) * (N ^ (2 / (10 : ℝ) ^ 18) / K) :=
      mul_le_mul_of_nonneg_left (commonDivisor_reciprocal_tail_M26 hN R S K D hR hS hK) (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
