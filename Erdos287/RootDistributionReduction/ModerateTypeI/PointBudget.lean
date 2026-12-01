import Erdos287.RootDistributionReduction.ModerateTypeI.PointMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

theorem rootColumnCoefficient_point_mass_bound {k n H : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (hlam : ∀ d, |lam d| ≤ 1) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (T : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ q ∈ T, ∑ aux ∈ retainedLabelCarrier lam.support, ‖rootColumnCoefficient A U e lam f 1 m 1 aux q‖) ≤
      ((A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m)).divisors.card : ℝ) ^ (H + 1) *
        ((retainedDivisorTupleBox A e (primeClassParameter A (e (.inl 0)) m)).card : ℝ) ^ 2 := by
  classical
  let M := A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m)
  let D := ((retainedDivisorTupleBox A e (primeClassParameter A (e (.inl 0)) m)).card : ℝ) ^ 2
  have hM0 : 0 < M := (Nat.zero_le _).trans_lt (primeForm_gt_variable A _ _)
  have hQ : T.filter (fun q ↦ q ∣ M) ⊆ M.divisors := fun q hq ↦
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, hM0.ne'⟩
  calc
    _ ≤ ∑ q ∈ T, retainedCRTPointTupleMass A U e lam q m * ‖squarefreeArithmeticFactor f q‖ :=
      sum_le_sum (fun q hq ↦ rootColumnCoefficient_aux_norm_sum_bound A U e lam f q m)
    _ ≤ ∑ q ∈ T, if q ∣ M then D * (q.divisors.card : ℝ) ^ H else 0 := by
      apply sum_le_sum
      intro q hq
      have hb := retainedCRTPointTupleMass_bound A U e lam hlam q m hm
      by_cases hdiv : q ∣ M
      · rw [ite_eq_left hdiv] at hb ⊢
        exact mul_le_mul hb ((squarefreeArithmeticFactor_norm f q).trans (hf q)) (norm_nonneg _) (sq_nonneg _)
      · rw [ite_eq_right hdiv] at hb ⊢
        exact mul_nonpos_of_nonpos_of_nonneg hb (norm_nonneg _)
    _ = ∑ q ∈ T.filter (fun q ↦ q ∣ M), D * (q.divisors.card : ℝ) ^ H := by rw [sum_filter]
    _ ≤ ∑ q ∈ M.divisors, D * (q.divisors.card : ℝ) ^ H :=
      sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ ↦ by dsimp [D]; positivity)
    _ ≤ ∑ _q ∈ M.divisors, D * (M.divisors.card : ℝ) ^ H := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hM0.ne' (Nat.dvd_of_mem_divisors hq))
    _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ]; dsimp [M, D]; ring

theorem retainedDivisorTupleBox_card_le_full {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (z : ℕ) :
    ((retainedDivisorTupleBox A e z).card : ℝ) ≤ ∏ i, ((A.primeForm i z).divisors.card : ℝ) := by
  classical
  have hcard : ((retainedDivisorTupleBox A e z).card : ℝ) =
      ∏ l : Fin n, ((A.primeForm (e (.inr l)) z).divisors.card : ℝ) := by
    simp only [retainedDivisorTupleBox, Fintype.card_piFinset, Nat.cast_prod]
  rw [hcard]
  have h0 : (1 : ℝ) ≤ (A.primeForm (e (.inl 0)) z).divisors.card :=
    one_le_divisor_card ((Nat.zero_le z).trans_lt (primeForm_gt_variable A _ _)).ne'
  have h1 : (1 : ℝ) ≤ (A.primeForm (e (.inl 1)) z).divisors.card :=
    one_le_divisor_card ((Nat.zero_le z).trans_lt (primeForm_gt_variable A _ _)).ne'
  calc
    _ ≤ (((A.primeForm (e (.inl 0)) z).divisors.card : ℝ) *
        (A.primeForm (e (.inl 1)) z).divisors.card) *
          ∏ l : Fin n, ((A.primeForm (e (.inr l)) z).divisors.card : ℝ) :=
      le_mul_of_one_le_left (prod_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) (one_le_mul_of_one_le_of_one_le h0 h1)
    _ = _ := by rw [← e.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]

theorem primeClassParameter_le_of_form_endpoint {k : ℕ} (A : IntegerTemplate k) (i : Fin k)
    {m R : ℕ} (hMR : m ≤ A.primeForm i R) : primeClassParameter A i m ≤ R := by
  have hh : m - 1 ≤ A.primeSlopes i * R := by
    change m ≤ A.primeSlopes i * R + 1 at hMR
    omega
  change (m - 1) / A.primeSlopes i ≤ R
  exact (Nat.div_le_div_right hh).trans_eq (Nat.mul_div_cancel_left R (A.primeSlopes_pos i))

attribute [local irreducible] sieveDimension M26

/-- All q, original retained lambda pairs and their roots are counted at one actual product first. -/
theorem actual_root_point_norm_mass_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (hH : H + 1 ≤ sieveDimension)
    (T : Finset ℕ) (m R : ℕ) (hm : 1 ≤ m) (hMR : m ≤ A.primeForm (e (.inl 0)) R)
    (hRN : (R : ℝ) ≤ 10 * N) :
    (∑ q ∈ T, ∑ aux ∈ retainedLabelCarrier
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f 1 m 1 aux q‖) ≤
      N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  let z := primeClassParameter A (e (.inl 0)) m
  have hz : (z : ℝ) ≤ 10 * N :=
    (show (z : ℝ) ≤ R by exact_mod_cast primeClassParameter_le_of_form_endpoint A _ hMR).trans hRN
  have hτ : ((A.primeForm (e (.inl 1)) z).divisors.card : ℝ) ^ (H + 1) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    divisor_pow_le_tiny_rpow_M26 hN ((Nat.zero_le z).trans_lt (primeForm_gt_variable A _ _))
      (primeForm_cube_bound_M26 A hD hN _ hz) hH
  have hret : ((retainedDivisorTupleBox A e z).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (retainedDivisorTupleBox_card_le_full A e z).trans (affine_divisorProduct_tiny_M26 A hD hN hz)
  apply (rootColumnCoefficient_point_mass_bound A _ e _ f
    (abs_sieveMarkedCoefficients_le_one e N (one_lt_of_M26_quarter_le hN)) hf T m hm).trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 :=
      mul_le_mul hτ (pow_le_pow_left₀ (by positivity) hret 2) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
