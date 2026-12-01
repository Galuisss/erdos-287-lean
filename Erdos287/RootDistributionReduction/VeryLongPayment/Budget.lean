import Erdos287.RootDistributionReduction.VeryLongPayment.Family

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 actualUnitHBBox gammaLargeCoefficient
  veryLongUnitHBOrder remainingUnitHBOrder

private theorem norm_hbFour_le {z₁ z₂ z₃ z₄ : ℂ} {E : ℝ}
    (h₁ : ‖z₁‖ ≤ E) (h₂ : ‖z₂‖ ≤ E) (h₃ : ‖z₃‖ ≤ E) (h₄ : ‖z₄‖ ≤ E) :
    ‖4 * z₁ - 6 * z₂ + 4 * z₃ - z₄‖ ≤ 15 * E := by
  calc
    _ ≤ ‖4 * z₁ - 6 * z₂ + 4 * z₃‖ + ‖z₄‖ := norm_sub_le _ _
    _ ≤ (‖4 * z₁ - 6 * z₂‖ + ‖4 * z₃‖) + ‖z₄‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖4 * z₁‖ + ‖6 * z₂‖ + ‖4 * z₃‖) + ‖z₄‖ :=
      add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ = 4 * ‖z₁‖ + 6 * ‖z₂‖ + 4 * ‖z₃‖ + ‖z₄‖ := by norm_num [norm_mul]
    _ ≤ _ := by linarith only [h₁, h₂, h₃, h₄]

private theorem canonicalGammaVeryLongPrimeError_def {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) :
    canonicalGammaVeryLongPrimeError A e N hN σ L R t =
      4 * veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 1 (A.primeForm (e (.inl 0)) L) t -
      6 * veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 2 (A.primeForm (e (.inl 0)) L) t +
      4 * veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 3 (A.primeForm (e (.inl 0)) L) t -
      veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 4 (A.primeForm (e (.inl 0)) L) t := rfl

theorem canonicalGammaVeryLongPrimeError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ)
    (hRN : (R : ℝ) ≤ 10 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    ‖canonicalGammaVeryLongPrimeError A e N hN σ L R t‖ ≤ N ^ (98 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hv := one_le_log_of_M26_quarter_le hN
  have hB : 0 < A.primeForm (e (.inl 0)) R :=
    lt_of_le_of_lt (Nat.zero_le R) (primeForm_gt_variable A (e (.inl 0)) R)
  have hcount := dyadic_box_count_M26 A hD hN (e (.inl 0)) hB hRN (le_refl _)
  have hj (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
      ‖veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ j
        (A.primeForm (e (.inl 0)) L) t‖ ≤ (100 * Real.log N) ^ 9 * N ^ (97 / 100 : ℝ) :=
    (veryLongUnitHBOrder_gamma_bound A e hD hN σ j L R t hj hj4 hRN htt).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount 9) (by positivity))
  have hnorm := norm_hbFour_le (hj 1 (by omega) (by omega)) (hj 2 (by omega) (by omega))
    (hj 3 (by omega) (by omega)) (hj 4 (by omega) (by omega))
  have hscale : 15 * ((100 * Real.log N) ^ 9 * N ^ (97 / 100 : ℝ)) ≤ N ^ (98 / 100 : ℝ) := by
    calc
      _ ≤ (100 * Real.log N) ^ 10 * N ^ (97 / 100 : ℝ) := by
        calc
          _ ≤ (100 * Real.log N) * ((100 * Real.log N) ^ 9 * N ^ (97 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hv]) (by positivity)
          _ = _ := by ring
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (97 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right (regular_polylog_budget_M26 hN (by norm_num : (10 : ℕ) ≤ 10 ^ 20))
          (by positivity)
      _ = N ^ ((97 / 100 : ℝ) + 1 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [canonicalGammaVeryLongPrimeError_def]
  exact hnorm.trans hscale



theorem canonicalGammaVeryLongPrimeError_Abel_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaVeryLongPrimeError A e N hN σ L R)‖ ≤ N ^ (98 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  apply finiteAbelTransform_norm_le _ _ hform
    ((one_le_log_of_M26_quarter_le hN).trans (Real.log_le_log hN0 hstart)) _ _
  intro t ht
  exact canonicalGammaVeryLongPrimeError_M26 A e hD hN σ L R t hRN (mem_Icc.mp ht).2

theorem canonicalGammaVeryLongPrimeError_Abel_pair_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaVeryLongPrimeError A e N hN σ L R)‖ ≤
        (1 / 1000000 : ℝ) * pairReference A N L R :=
  (canonicalGammaVeryLongPrimeError_Abel_M26 A e hD hN σ L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow
      (by norm_num : (98 / 100 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))

end
end Erdos287.PairPrimeMoment
