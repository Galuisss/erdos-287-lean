import Erdos287.RootDistributionReduction.RhoUnitBudget
import Erdos287.RootDistributionReduction.PrincipalFunctionalBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment

attribute [local irreducible] sieveDimension M26

def canonicalGammaLargeUnitPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedUnitPrefix A e N hN L
    ((fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q))
      (actualRhoTwoStageCoefficient A e N hN L R) t

def canonicalRhoUnitPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  (actualTwoStageMain A e N hN L R : ℂ) *
    canonicalWeightedUnitPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

theorem canonicalRemainingUnitPrimeError_eq_gamma_sub_rho {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) :
    canonicalRemainingUnitPrimeError A e N hN L R =
      canonicalGammaLargeUnitPrimeError A e N hN L R - canonicalRhoUnitPrimeError A e N hN L R := rfl

theorem canonicalRhoUnitPrimeError_Abel_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalRhoUnitPrimeError A e N hN L R)‖ ≤ N ^ (99 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have hΘ : ‖(actualTwoStageMain A e N hN L R : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact actualTwoStageMain_abs_le_four A e N hN L R
  have hc : (4 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (4 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  apply finiteAbelTransform_norm_le _ _ hform
    ((one_le_log_of_M26_quarter_le hN).trans (Real.log_le_log hN0 hstart)) _ _
  intro t ht
  unfold canonicalRhoUnitPrimeError
  rw [norm_mul]
  calc
    _ ≤ 4 * N ^ (49 / 50 : ℝ) := mul_le_mul hΘ (canonicalRhoUnitPrefixError_M26 A e hD hN L R t hNL hRN ht)
      (norm_nonneg _) (by norm_num)
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (49 / 50 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = N ^ (981 / 1000 : ℝ) := by rw [← Real.rpow_add hN0]; congr 1; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- The complete original S2 error now leaves exactly the actual large Γ
unit-centered HB functional. The entire small ρ branch is paid individually. -/
theorem retainedFullSignedRemainder_gamma_large_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaLargeUnitPrimeError A e N hN L R)‖ ≤ (4 / 1000000 : ℝ) * pairReference A N L R := by
  have hρ := (canonicalRhoUnitPrimeError_Abel_M26 A e hD hN L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow
      (by norm_num : (99 / 100 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))
  have hunit := retainedFullSignedRemainder_unit_remaining_error_M26 A e hD hN L R hNL hLR hRN hwindow
  rw [canonicalRemainingUnitPrimeError_eq_gamma_sub_rho, map_sub] at hunit
  have he (a b c : ℂ) : a - b = (a - (b - c)) - c := by ring
  rw [he _ _ (finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (canonicalRhoUnitPrimeError A e N hN L R))]
  exact (norm_sub_le _ _).trans ((add_le_add hunit hρ).trans_eq (by ring))

end

end Erdos287.PairPrimeMoment
