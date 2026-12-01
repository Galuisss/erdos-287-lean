import Erdos287.RootDistributionReduction.Endpoints

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

theorem maynardWeight_le_divisorProduct_sq {k : ℕ} (A : IntegerTemplate k)
    (lam : (Fin k → ℕ) →₀ ℝ) (hcoeff : ∀ d, |lam d| ≤ 1) (r : ℕ) :
    A.maynardWeight lam r ≤ (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ^ 2 := by
  classical
  change squareWeight A.primeSlopes lam r ≤ _
  rw [← weight_eq_squareWeight, weight]
  simp only [IntegerTemplate.affineForm_primeSlopes]
  let P := Fintype.piFinset (fun i ↦ (A.primeForm i r).divisors)
  have hsum : |∑ d ∈ P, lam d| ≤ ∏ i, ((A.primeForm i r).divisors.card : ℝ) := by
    calc
      _ ≤ ∑ d ∈ P, |lam d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ P, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ hcoeff d
      _ = _ := by simp [P, Fintype.card_piFinset, Nat.cast_prod]
  convert pow_le_pow_left₀ (abs_nonneg _) hsum 2 using 1
  rw [sq_abs]
  apply congrArg (fun x : ℝ ↦ x ^ 2)
  exact Finset.sum_congr (by ext d; simp [P]) (fun d hd ↦ rfl)

attribute [local irreducible] sieveDimension M26

theorem affine_divisorProduct_tiny_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : (r : ℝ) ≤ 10 * N) :
    (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hform (i : Fin sieveDimension) : (A.primeForm i r : ℝ) ≤ N ^ 3 := primeForm_cube_bound_M26 A hD hN i hr
  have hi (i : Fin sieveDimension) : ((A.primeForm i r).divisors.card : ℝ) ^ sieveDimension ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    divisor_pow_le_tiny_rpow_M26 hN ((Nat.zero_le r).trans_lt (primeForm_gt_variable A i r)) (hform i) le_rfl
  have hp : (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ^ sieveDimension ≤
      (N ^ (1 / (10 : ℝ) ^ 18)) ^ sieveDimension := by
    rw [← Finset.prod_pow]
    have ht := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (i : Fin sieveDimension) _ ↦ pow_nonneg (by positivity) sieveDimension) (fun i _ ↦ hi i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using ht
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _) sieveDimension_pos.ne').mp hp

theorem joint_maynardWeight_tiny_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : (r : ℝ) ≤ 10 * N) :
    A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hc : ∀ d, |sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) d| ≤ 1 :=
    fun d ↦ abs_sieve_jointSmallCoefficients_le_one e _ _ _ _ d
  calc
    _ ≤ (∏ i, ((A.primeForm i r).divisors.card : ℝ)) ^ 2 := maynardWeight_le_divisorProduct_sq A _ hc r
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (affine_divisorProduct_tiny_M26 A hD hN hr) 2
    _ = _ := by rw [← Real.rpow_mul_natCast (pos_of_M26_quarter_le hN).le]; congr 1; ring

theorem actualUpperWeight_le_divisor_fourth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : 0 < m) : actualUpperWeight A e N hN L R m ≤ (m.divisors.card : ℝ) ^ 4 := by
  have heq := LinearSieve.sum_divisors_twoStageCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N)
    (stage_products_coprime A e N hN L R) m hm
  change (∑ q ∈ m.divisors, actualCoefficient A e N hN L R q) = actualUpperWeight A e N hN L R m at heq
  rw [← heq]
  calc
    _ ≤ ∑ q ∈ m.divisors, |actualCoefficient A e N hN L R q| := Finset.sum_le_sum fun q _ ↦ le_abs_self _
    _ ≤ ∑ q ∈ m.divisors, (m.divisors.card : ℝ) ^ 3 := by
      apply Finset.sum_le_sum
      intro q hq
      apply (actualCoefficient_divisor_bound_M26 A e N hN L R q).trans
      apply pow_le_pow_left₀ (by positivity) _ 3
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' (Nat.dvd_of_mem_divisors hq))
    _ = _ := by simp; ring

def rawSieveWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ) : ℝ :=
  A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r *
    actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r)

theorem rawSieveWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ) :
    0 ≤ rawSieveWeight A e N hN L R r :=
  mul_nonneg (A.maynardWeight_nonneg _ _) (actualUpperWeight_nonneg A e N hN L R _)

theorem rawSieveWeight_tiny_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {r : ℕ} (hr : (r : ℝ) ≤ 10 * N) :
    rawSieveWeight A e N hN L R r ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hp : 0 < A.primeForm (e (.inl 1)) r := (Nat.zero_le r).trans_lt (primeForm_gt_variable A _ r)
  have hform : (A.primeForm (e (.inl 1)) r : ℝ) ≤ N ^ 3 := primeForm_cube_bound_M26 A hD hN _ hr
  have hupper := (actualUpperWeight_le_divisor_fourth A e N hN L R hp).trans
    (divisor_pow_le_tiny_rpow_M26 hN hp hform (by have := sieveDimension_ge_26; omega : 4 ≤ sieveDimension))
  have hw := joint_maynardWeight_tiny_M26 A e hD hN hr
  unfold rawSieveWeight
  apply (mul_le_mul hw hupper (actualUpperWeight_nonneg A e N hN L R _) (by positivity)).trans_eq
  rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]
  congr 1
  ring

end

end Erdos287.PairPrimeMoment
