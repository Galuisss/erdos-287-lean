import Erdos287.Selberg.TruncatedOptimalWeights

/-! Concrete finite Selberg square weights and their exact local-density main term. -/

namespace Erdos287.Selberg

noncomputable section

open Finset

def squareWeight (S : BoundingSieve) (R n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors, truncatedSelbergOptimalLambda S R d) ^ 2

def expandedCoefficient (S : BoundingSieve) (R : ℕ) : ℕ → ℝ :=
  BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda S R)

theorem squareWeight_nonneg (S : BoundingSieve) (R n : ℕ) : 0 ≤ squareWeight S R n :=
  sq_nonneg _

theorem squareWeight_prime (S : BoundingSieve) {R p : ℕ} (hR : 1 ≤ R)
    (hp : p.Prime) (hpR : R < p) : squareWeight S R p = 1 := by
  have hp0 : truncatedSelbergOptimalLambda S R p = 0 := by
    apply truncatedSelbergOptimalLambda_eq_zero_of_not_mem
    simp only [truncatedSelbergCarrier, mem_filter]
    omega
  rw [squareWeight, hp.sum_divisors, hp0, truncatedSelbergOptimalLambda_one S hR]
  norm_num

theorem expandedCoefficient_upperMoebius (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    BoundingSieve.IsUpperMoebius (expandedCoefficient S R) :=
  BoundingSieve.upperMoebius_lambdaSquared _ (truncatedSelbergOptimalLambda_one S hR)

theorem expandedCoefficient_main (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    (∑ d ∈ S.prodPrimes.divisors, expandedCoefficient S R d * S.nu d) =
      1 / truncatedSelbergDenominator S R :=
  mainSum_truncatedSelbergOptimalLambda S hR

theorem expandedCoefficient_support (S : BoundingSieve) {R n : ℕ}
    (hn : expandedCoefficient S R n ≠ 0) : n ∣ S.prodPrimes ∧ n ≤ R ^ 2 := by
  unfold expandedCoefficient BoundingSieve.lambdaSquared at hn
  obtain ⟨d, hd, hdv⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨e, he, hde⟩ := exists_ne_zero_of_sum_ne_zero hdv
  split_ifs at hde with hne
  · obtain ⟨hd0, he0⟩ := mul_ne_zero_iff.mp hde
    obtain ⟨hdP, hdR⟩ := truncatedSelbergOptimalLambda_support hd0
    obtain ⟨heP, heR⟩ := truncatedSelbergOptimalLambda_support he0
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos heP (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
    subst n
    exact ⟨Nat.lcm_dvd hdP heP,
      (Nat.lcm_le_mul hdpos hepos).trans (by simpa only [pow_two] using Nat.mul_le_mul hdR heR)⟩
  · contradiction

theorem abs_expandedCoefficient_le_divisor_sq (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R)
    (n : ℕ) : |expandedCoefficient S R n| ≤ (n.divisors.card : ℝ) ^ 2 := by
  unfold expandedCoefficient BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ d ∈ n.divisors, ∑ e ∈ n.divisors,
        |if n = Nat.lcm d e then truncatedSelbergOptimalLambda S R d *
          truncatedSelbergOptimalLambda S R e else 0| := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (abs_truncatedSelbergOptimalLambda_le_one S hR)
          (abs_truncatedSelbergOptimalLambda_le_one S hR) (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num)
      · norm_num
    _ = _ := by simp [pow_two]

end

end Erdos287.Selberg
