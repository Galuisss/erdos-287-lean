import Erdos287.ClassicalDI.TypeI.FirstSource
import Erdos287.ClassicalDI.NonSpectral.WeightBounds
import Erdos287.RootDistributionReduction.ModerateTypeI.CenteredPoint

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actual_root_point_norm_mass_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (hH : H + 1 ≤ sieveDimension)
    (T : Finset ℕ) (m R : ℕ) (hm : 1 ≤ m) (hMR : m ≤ A.primeForm (e (.inl 0)) R)
    (hRN : (R : ℝ) ≤ 40 * N) :
    (∑ q ∈ T, ∑ aux ∈ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
      ‖rootColumnCoefficient A preCutoff e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
        f 1 m 1 aux q‖) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  let z := primeClassParameter A (e (.inl 0)) m
  have hz : (z : ℝ) ≤ 40 * N :=
    (show (z : ℝ) ≤ R by exact_mod_cast primeClassParameter_le_of_form_endpoint A _ hMR).trans hRN
  have hτ := NonSpectral.divisor_pow_le_tiny_rpow_M0 hN
    ((Nat.zero_le z).trans_lt (primeForm_gt_variable A (e (.inl 1)) z))
    (NonSpectral.primeForm_cube_bound A hD hN (e (.inl 1)) hz) hH
  have hret : ((retainedDivisorTupleBox A e z).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (retainedDivisorTupleBox_card_le_full A e z).trans
      (NonSpectral.affine_divisorProduct_tiny_M0 A hD hN hz)
  apply (rootColumnCoefficient_point_mass_bound A preCutoff e _ f
    (Dispersion.abs_markedCoefficients_le_one e N _) hf T m hm).trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 :=
      mul_le_mul hτ (pow_le_pow_left₀ (by positivity) hret 2) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]; congr 1; ring

def actualRootDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) : ℝ := by
  classical
  exact if h : Dispersion.poissonLabelGood A e N 1 aux q then
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1 a‖) /
      (firstLabelModulus A e 1 aux q).totient
  else 0

theorem actualRootDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) : 0 ≤ actualRootDensityMass A e N hN f q aux := by
  unfold actualRootDensityMass
  split_ifs <;> positivity

theorem actualRootDensityMass_bound_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (q aux : ℕ) (hq : 0 < q) (haux : 0 < aux) :
    actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f q aux ≤
      N ^ (1 / (10 : ℝ) ^ 18) * ((q.divisors.card : ℝ) ^ H / q.totient) *
        (1 / (aux.totient : ℝ)) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφa : (0 : ℝ) < aux.totient := by exact_mod_cast Nat.totient_pos.mpr haux
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · rw [actualRootDensityMass, dite_eq_left h, retainedRootWFWeight_l1]
    have hmass := Dispersion.retainedRootCoefficient_l1_bound A preCutoff e hN aux h.1 h.2.1 h.2.2.1
    have hqcop : q.Coprime aux := Nat.Coprime.of_dvd_right
      (dvd_mul_left aux (modulus A)) (by simpa only [mul_one] using h.2.2.2.2.1)
    have hφ := canonicalPrimeModulus_totient_lower A preCutoff e q aux hq haux hqcop
    have hden : (0 : ℝ) < (firstLabelModulus A e 1 aux q).totient := by
      simpa only [firstLabelModulus, mul_one, SieveModel.modulus] using
        (show (0 : ℝ) < (A.primeSlopes (e (.inl 0)) *
          (preSieveModulus preCutoff A.modulus * aux * q)).totient by
          exact_mod_cast Nat.totient_pos.mpr (canonical_prime_modulus_pos A preCutoff e haux hq))
    have hφR : (q.totient : ℝ) * aux.totient ≤ (firstLabelModulus A e 1 aux q).totient := by
      simpa only [firstLabelModulus, mul_one, SieveModel.modulus, Nat.cast_mul] using
        (show ((q.totient * aux.totient : ℕ) : ℝ) ≤
          (A.primeSlopes (e (.inl 0)) *
            (preSieveModulus preCutoff A.modulus * aux * q)).totient by exact_mod_cast hφ)
    calc
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * (q.divisors.card : ℝ) ^ H) /
          (firstLabelModulus A e 1 aux q).totient := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul hmass ((squarefreeArithmeticFactor_norm f q).trans (hf q))
          (norm_nonneg _) (by positivity)
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * (q.divisors.card : ℝ) ^ H) /
          ((q.totient : ℝ) * aux.totient) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hφq hφa) hφR
      _ = _ := by field_simp
  · rw [actualRootDensityMass, dite_eq_right h]
    positivity

theorem actualRootDensityMass_sum_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (hH : H + 1 ≤ 3000000000000000000)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N) :
    (∑ q ∈ T, ∑ aux ∈ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
      actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f q aux) ≤
      N ^ (3 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  let Q := retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support
  have hTsub : T ⊆ Icc 1 ⌊N⌋₊ := fun q hq => mem_Icc.mpr ⟨(hT q hq).1, Nat.le_floor (hT q hq).2⟩
  have hQsub : Q ⊆ Icc 1 ⌊N⌋₊ := by
    intro aux ha
    have hh := retainedLabelCarrier_bounds e hN1 ha
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor (hh.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [δ] : 2 * δ ≤ (1 : ℝ))).trans_eq
        (Real.rpow_one N)))⟩
  have hsumT : (∑ q ∈ T, (q.divisors.card : ℝ) ^ H / q.totient) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)).trans
      (reciprocal_divisor_totient_budget_M26 (Threshold.legacy_quarter_le hN) hH ⌊N⌋₊ (Nat.floor_le hN0.le))
  have hsumQ : (∑ aux ∈ Q, 1 / (aux.totient : ℝ)) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hh := reciprocal_divisor_totient_budget_M26 (Threshold.legacy_quarter_le hN) (H := 0)
      (by norm_num : 0 + 1 ≤ 3000000000000000000) ⌊N⌋₊ (Nat.floor_le hN0.le)
    simp only [pow_zero] at hh
    exact (sum_le_sum_of_subset_of_nonneg hQsub (fun _ _ _ => by positivity)).trans hh
  calc
    _ ≤ ∑ q ∈ T, ∑ aux ∈ Q, N ^ (1 / (10 : ℝ) ^ 18) *
        ((q.divisors.card : ℝ) ^ H / q.totient) * (1 / (aux.totient : ℝ)) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro aux ha
      exact actualRootDensityMass_bound_M0 A e hN f hf q aux (hT q hq).1
        (retainedLabelCarrier_bounds e hN1 ha).1
    _ = N ^ (1 / (10 : ℝ) ^ 18) * (∑ q ∈ T, (q.divisors.card : ℝ) ^ H / q.totient) *
        (∑ aux ∈ Q, 1 / (aux.totient : ℝ)) := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

end
end Erdos287.ClassicalDI.TypeI
