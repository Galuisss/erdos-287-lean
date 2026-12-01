import Erdos287.RootDistributionReduction.RemainingUnitFunctional
import Erdos287.RootDistributionReduction.PrincipalRootBudget
import Erdos287.RootDistributionReduction.PrincipalCoefficientMass
import Erdos287.RootDistributionReduction.TotientMain.FunctionalPayment

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem canonicalWeightedPrincipalPrefix_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (t : ℕ)
    (hNL : N ≤ L) (hXt : A.primeForm (e (.inl 0)) L ≤ t)
    (htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖canonicalWeightedPrincipalPrefix A e N hN L Q w t‖ ≤
      N ^ (973 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) *
        ∑ q ∈ Q, ‖w q‖ / q.totient := by
  have hN0 := pos_of_M26_quarter_le hN
  have hNX : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  unfold canonicalWeightedPrincipalPrefix
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ Q, ‖w q‖ * (N ^ (973 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) / q.totient) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (canonicalRetainedPrincipalPrefixError_bound_M26 A e hD hN q _ t
        (hQ q hq).1 (hQ q hq).2 hNX hXt htN) (norm_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring

theorem canonicalRemainingPrincipalError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (ht : t ∈ Icc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)) :
    ‖canonicalRemainingPrincipalError A e N hN L R t‖ ≤ N ^ (49 / 50 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hv := one_le_log_of_M26_quarter_le hN
  have htt := mem_Icc.mp ht
  have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt.2).trans
      (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  have hΓ := canonicalWeightedPrincipalPrefix_bound_M26 A e hD hN L
    ((fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q))
    (actualRhoTwoStageCoefficient A e N hN L R)
    (fun q hq ↦ fusedSieveCarrier_bounds hN1 (mem_filter.mp hq).1) t hNL htt.1 htN
  have hρ := canonicalWeightedPrincipalPrefix_bound_M26 A e hD hN L
    (rhoSieveCarrier N) (actualRhoCoefficient A N)
    (fun q hq ↦ rhoSieveCarrier_bounds hN1 hq) t hNL htt.1 htN
  have hΓmass := actualRhoTwoStage_totient_mass_M26 A e N hN L R
    ((fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q))
  have hρmass := TotientMain.actualRho_totient_mass_M26 A N hN (rhoSieveCarrier N)
  have hpoly (J : ℕ) (hJ : J ≤ 10 ^ 20) : (1 + Real.log N) ^ J ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Real.log N)
      (by linarith only [hv] : 1 + Real.log N ≤ 100 * Real.log N) J).trans (regular_polylog_budget_M26 hN hJ)
  have hΓ' := hΓ.trans (mul_le_mul_of_nonneg_left (hΓmass.trans (hpoly 128 (by norm_num))) (by positivity))
  have hρ' := hρ.trans (mul_le_mul_of_nonneg_left (hρmass.trans (hpoly 8 (by norm_num))) (by positivity))
  have hΘ : ‖(actualTwoStageMain A e N hN L R : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact actualTwoStageMain_abs_le_four A e N hN L R
  have hAi : (1 : ℝ) ≤ A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have hc : (5 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (show (5 : ℝ) ≤ 16 * A.primeSlopes (e (.inl 0)) by linarith only [hAi]).trans
      (sixteen_slope_tiny_M26 A hD hN _)
  unfold canonicalRemainingPrincipalError
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  calc
    _ ≤ 5 * (N ^ (973 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) := by
      have hh := mul_le_mul hΘ hρ' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith only [hΓ', hh]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) *
        (N ^ (973 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = N ^ (973 / 1000 + 2 * sieveDelta + 3 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])

theorem canonicalRemainingPrincipalError_Abel_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalRemainingPrincipalError A e N hN L R)‖ ≤ N ^ (49 / 50 : ℝ) := by
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  apply finiteAbelTransform_norm_le _ _ hform
    ((one_le_log_of_M26_quarter_le hN).trans (Real.log_le_log (pos_of_M26_quarter_le hN) hstart)) _ _
  exact fun t ht ↦ canonicalRemainingPrincipalError_M26 A e hD hN L R t hNL hLR hRN ht

/-- Combined small-modulus BV, the signed Euler density, and the entire
principal-character centering correction are all paid in the original S2 functional. -/
theorem retainedFullSignedRemainder_unit_remaining_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalRemainingUnitPrimeError A e N hN L R)‖ ≤ (3 / 1000000 : ℝ) * pairReference A N L R := by
  have hprincipal := (canonicalRemainingPrincipalError_Abel_M26 A e hD hN L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow
      (by norm_num : (49 / 50 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))
  have hremaining := TotientMain.retainedFullSignedRemainder_remaining_error_M26 A e hD hN L R hNL hLR hRN hwindow
  have he : canonicalRemainingPrimeError A e N hN L R =
      canonicalRemainingUnitPrimeError A e N hN L R + canonicalRemainingPrincipalError A e N hN L R :=
    funext (canonicalRemainingPrimeError_unit_center A e N hN L R)
  rw [he, map_add] at hremaining
  have hsplit (a b c : ℂ) : a - b = (a - (b + c)) + c := by ring
  rw [hsplit _ _ (finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (canonicalRemainingPrincipalError A e N hN L R))]
  exact (norm_add_le _ _).trans ((add_le_add hremaining hprincipal).trans_eq (by ring))

end

end Erdos287.PairPrimeMoment
