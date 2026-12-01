import Erdos287.ClassicalDI.NonSpectral.Principal.RootBounds
import Erdos287.ClassicalDI.NonSpectral.MainBound
import Erdos287.RootDistributionReduction.FiniteAbelNorm
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.ClassicalDI.NonSpectral.Principal

noncomputable section

open Finset SinglePrimeMoment
open Erdos287.PairPrimeMoment (regular_polylog_budget_M26 finiteAbelTransform finiteAbelTransform_norm_le)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem canonicalWeightedPrincipalPrefix_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L : ℕ) (Q : Finset ℕ) (w : ArithmeticFunction ℂ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (t : ℕ)
    (hNL : N ≤ L) (hXt : A.primeForm (e (.inl 0)) L ≤ t)
    (htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖canonicalWeightedPrincipalPrefix A e N hN L Q w t‖ ≤
      N ^ (973 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) *
        ∑ q ∈ Q, ‖w q‖ / q.totient := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hNX : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  unfold canonicalWeightedPrincipalPrefix
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ Q, ‖w q‖ * (N ^ (973 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) / q.totient) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (canonicalRetainedPrincipalPrefixError_bound_M0 A e hD hN q _ t
        (hQ q hq).1 (hQ q hq).2 hNX hXt htN) (norm_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring

theorem canonicalRemainingPrincipalError_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (ht : t ∈ Icc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)) :
    ‖canonicalRemainingPrincipalError A e N hN L R t‖ ≤ N ^ (49 / 50 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hv := Threshold.one_le_log_of_quarter_le hN
  have htt := mem_Icc.mp ht
  have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt.2).trans
      (Dispersion.primeForm_endpoint_bounds A hD hN _ hRN)
  have hΓ := canonicalWeightedPrincipalPrefix_bound_M0 A e hD hN L
    (SieveModel.fusedSieveCarrier N)
    (Dispersion.gammaLargeCoefficient A e N hN L R)
    (fun q hq ↦ fusedSieveCarrier_bounds hN1 hq) t hNL htt.1 htN
  have hρ := canonicalWeightedPrincipalPrefix_bound_M0 A e hD hN L
    (SieveModel.rhoSieveCarrier N) (SieveModel.actualRhoCoefficient A N)
    (fun q hq ↦ rhoSieveCarrier_bounds hN1 hq) t hNL htt.1 htN
  have hΓmass := gammaLargeCoefficient_totient_mass_M0 A e N hN L R
    (SieveModel.fusedSieveCarrier N)
  have hρmass := Density.actualRho_totient_mass_M0 A N hN (SieveModel.rhoSieveCarrier N)
  have hpoly (J : ℕ) (hJ : J ≤ 10 ^ 20) : (1 + Real.log N) ^ J ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Real.log N)
      (by linarith only [hv] : 1 + Real.log N ≤ 100 * Real.log N) J).trans (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) hJ)
  have hΓ' := hΓ.trans (mul_le_mul_of_nonneg_left (hΓmass.trans (hpoly 128 (by norm_num))) (by positivity))
  have hρ' := hρ.trans (mul_le_mul_of_nonneg_left (hρmass.trans (hpoly 8 (by norm_num))) (by positivity))
  have hΘ : ‖(SieveModel.actualMain A e N hN L R : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact actualMain_abs_le_four A e N hN L R
  have hc : (5 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    constant_le_omega A hD hN (by norm_num)
  unfold canonicalRemainingPrincipalError
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  calc
    _ ≤ 5 * (N ^ (973 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) := by
      have hh := mul_le_mul hΘ hρ' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith only [hΓ', hh]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) *
        (N ^ (973 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = N ^ (973 / 1000 + 2 * δ + 3 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])

theorem canonicalRemainingPrincipalError_Abel_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalRemainingPrincipalError A e N hN L R)‖ ≤ N ^ (49 / 50 : ℝ) := by
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  apply finiteAbelTransform_norm_le _ _ hform
    ((Threshold.one_le_log_of_quarter_le hN).trans (Real.log_le_log (Threshold.pos_of_quarter_le hN) hstart)) _ _
  exact fun t ht ↦ canonicalRemainingPrincipalError_M0 A e hD hN L R t hNL hLR hRN ht



end
end Erdos287.ClassicalDI.NonSpectral.Principal
