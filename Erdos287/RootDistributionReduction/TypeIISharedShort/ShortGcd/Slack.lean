import Erdos287.RootDistributionReduction.TypeIIDeletions

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions SinglePrimeMoment BFMCoefficients

theorem typeIIShared_quotient_pair_weight_slack (d : LabelRole → ℕ) (J : ℕ)
    (hD : ∀ role, (1 : ℝ) ≤ (d role).divisors.card) :
    ((d (false, true)).divisors.card : ℝ) * (d (true, true)).divisors.card *
        (∏ role, ((d role).divisors.card : ℝ) ^ J) ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ (J + 1) := by
  have he : (∏ role, ((d role).divisors.card : ℝ)) =
      (d (false, false)).divisors.card * (d (false, true)).divisors.card *
        ((d (true, false)).divisors.card * (d (true, true)).divisors.card) := by
    simpa only [pow_one] using prod_four_labels d 1
  have hpair : ((d (false, true)).divisors.card : ℝ) * (d (true, true)).divisors.card ≤
      ∏ role, ((d role).divisors.card : ℝ) := by
    rw [he]
    exact mul_le_mul
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (hD (false, false)))
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (hD (true, false)))
      (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_right hpair (prod_nonneg fun role hr => by positivity)).trans_eq
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro role hr
  rw [pow_succ]
  ring

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_sieve_quotient_weight_norm {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R : Region ι) {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z)) (κ : ℂ)
    (hκ : ‖κ‖ ≤ ((d (false, true)).divisors.card : ℝ) * (d (true, true)).divisors.card) :
    ‖κ * sieveTypeIILabelCoefficient A e N hN f z d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ typeIILabelExponent := by
  have hraw := scaledRootPairLabelCoefficient_norm (H := 10 ^ 18 + 6)
    (J := typeIILabelExponent - 1) A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N hN) f R hz d (abs_sieveMarkedCoefficients_le_one e N hN) hf
    (by norm_num) (by norm_num [typeIILabelExponent]) (by norm_num [typeIILabelExponent])
  rw [norm_mul]
  apply (mul_le_mul hκ hraw (norm_nonneg _) (by positivity)).trans
  have hs := typeIIShared_quotient_pair_weight_slack d (typeIILabelExponent - 1)
    (fun role => TypeIIDeletions.one_le_divisor_card (squarefree_labels_divisor _ d hd role).2.ne_zero)
  simpa only [Nat.sub_add_cancel (show 1 ≤ typeIILabelExponent by norm_num [typeIILabelExponent])] using hs

end
end Erdos287.PairPrimeMoment
