import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Actual

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def wfCoprimePrefixDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (R S K D : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (· ≤ K), ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S,
    if d ∣ r ∧ d ∣ s then ‖squarefreeArithmeticFactor g s‖ *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        actualSplitRootDensityMass A e N hN f s aux r else 0

theorem wfCoprimePrefixDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (R S K D : ℕ) :
    0 ≤ wfCoprimePrefixDensityMass A e N hN f g R S K D := by
  unfold wfCoprimePrefixDensityMass
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro r hr
  apply sum_nonneg
  intro s hs
  split_ifs
  · exact mul_nonneg (norm_nonneg _)
      (sum_nonneg fun _ _ ↦ actualSplitRootDensityMass_nonneg A e N hN f s _ r)
  · exact le_rfl

theorem wfCoprimePrefixDensityMass_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R S K D : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hRS : ((R * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    wfCoprimePrefixDensityMass A e N hN f g R S K D ≤ K * N ^ (7 * DITail.omega) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hrangeR : ∀ r ∈ Icc 1 R, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ) := by
    intro r hr
    exact ⟨(mem_Icc.mp hr).1, (by exact_mod_cast (mem_Icc.mp hr).2 : (r : ℝ) ≤ R).trans hR⟩
  have hrangeS : ∀ s ∈ Icc 1 S, 0 < s ∧ (s : ℝ) ≤ N ^ (3 : ℕ) := by
    intro s hs
    exact ⟨(mem_Icc.mp hs).1, (by exact_mod_cast (mem_Icc.mp hs).2 : (s : ℝ) ≤ S).trans hS⟩
  have hpair : (∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S, ‖squarefreeArithmeticFactor g s‖ *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        actualSplitRootDensityMass A e N hN f s aux r) ≤ N ^ (7 * DITail.omega) := by
    calc
      _ ≤ ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S,
          N ^ (5 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ := by
        apply sum_le_sum
        intro r hr
        apply sum_le_sum
        intro s hs
        apply actualSplitRootDensityMass_aux_mean_M26 A e hN f g hf hg r s
          (hrangeR r hr).1 (hrangeS s hs).1 (hrangeR r hr).2 (hrangeS s hs).2
        exact (show ((r * s : ℕ) : ℝ) ≤ (R * S : ℕ) by
          exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2).trans hRS
      _ = N ^ (5 / (10 : ℝ) ^ 18) * (∑ r ∈ Icc 1 R, (r : ℝ)⁻¹) *
          (∑ s ∈ Icc 1 S, (s : ℝ)⁻¹) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
      _ ≤ N ^ (5 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (positive_label_reciprocal_sum_M26 hN _ hrangeR) (by positivity))
          (positive_label_reciprocal_sum_M26 hN _ hrangeS) (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num [DITail.omega]
  have hcard : (((Icc 1 D).filter (· ≤ K)).card : ℝ) ≤ K := by
    have hsub : (Icc 1 D).filter (· ≤ K) ⊆ Icc 1 K := by
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩
    exact_mod_cast (card_le_card hsub).trans_eq (by simp)
  unfold wfCoprimePrefixDensityMass
  calc
    _ ≤ ∑ _d ∈ (Icc 1 D).filter (· ≤ K), N ^ (7 * DITail.omega) := by
      apply sum_le_sum
      intro d hd
      apply le_trans _ hpair
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro s hs
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ actualSplitRootDensityMass_nonneg A e N hN f s _ r)
    _ = (((Icc 1 D).filter (· ≤ K)).card : ℝ) * N ^ (7 * DITail.omega) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end

end Erdos287.PairPrimeMoment
