import Erdos287.RootDistributionReduction.UnitRootGRH
import Erdos287.RootDistributionReduction.PrincipalCoefficientMass
import Erdos287.RootDistributionReduction.RemainingUnitFunctional

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem actualCanonicalUnitRootWindow_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |actualCanonicalUnitRootWindow A e N hN q aux X Y| ≤
      N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · rw [actualCanonicalUnitRootWindow, dite_eq_left h]
    letI : NeZero q := ⟨hq.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) hq).ne'⟩
    have hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
      simpa only [mul_one] using h.2.2.2.2.1
    have hslope : (A.primeSlopes (e (.inl 1))).Coprime q := by simpa only [mul_one] using h.2.2.2.2.2
    have hsize : (Q : ℝ) ≤ N ^ (11 / 20 : ℝ) := canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.1 hqN
    have hmass := actual_retainedRootCoefficient_l1_M26 A (preSieveCutoff sieveDimension) e hN aux h.1 h.2.1 h.2.2.1
    unfold canonicalUnitRootWindow
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux,
          |retainedRootCoefficient A (preSieveCutoff sieveDimension) e
            (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a h.2.1| * N ^ (974 / 1000 : ℝ) := by
        apply sum_le_sum
        intro a ha
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (rootUnitMangoldtWindow_bound_M26 A hD hN Q _ X Y
          (canonicalPrimeResidue_coprime A _ e aux q a h.2.1 hmain hslope ha) hsize hNX hXY hYN) (abs_nonneg _)
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (974 / 1000 : ℝ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  · rw [actualCanonicalUnitRootWindow, dite_eq_right h, abs_zero]
    positivity

theorem canonicalRetainedUnitPrefixError_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖canonicalRetainedUnitPrefixError A e N hN q X Y‖ ≤
      N ^ (974 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hcard : ((combinedBVAuxiliaryLabels A e N hN).card : ℝ) ≤ N ^ (2 * sieveDelta) := by
    apply le_trans _ (actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN))
    exact_mod_cast (card_filter_le _ _)
  unfold canonicalRetainedUnitPrefixError
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _aux ∈ combinedBVAuxiliaryLabels A e N hN, N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro aux haux
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact actualCanonicalUnitRootWindow_bound_M26 A e hD hN q aux X Y hq hqN hNX hXY hYN
    _ = ((combinedBVAuxiliaryLabels A e N hN).card : ℝ) * N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (2 * sieveDelta) * N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem actualRhoCoefficient_l1_M26 (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ q ∈ rhoSieveCarrier N, ‖actualRhoCoefficient A N q‖) ≤
      N ^ (4 * sieveDelta ^ 2 + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hs (q : ℕ) (hq : q ∈ rhoSieveCarrier N) : 0 < q ∧ (q : ℝ) ≤ N ^ (4 * sieveDelta ^ 2) := by
    have hh := mem_Icc.mp hq
    exact ⟨hh.1, (show (q : ℝ) ≤ ⌊N ^ (4 * sieveDelta ^ 2)⌋₊ by exact_mod_cast hh.2).trans (Nat.floor_le (by positivity))⟩
  have hcard := positive_nat_finset_card_le (rhoSieveCarrier N) (by positivity) hs
  have hnorm (q : ℕ) (hq : q ∈ rhoSieveCarrier N) : ‖actualRhoCoefficient A N q‖ ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply (rhoExpandedCoefficient_norm _ _ _ _ q).trans
    apply divisor_pow_le_tiny_rpow_M26 hN (hs q hq).1 _ ((by norm_num : 2 ≤ 26).trans sieveDimension_ge_26)
    exact (hs q hq).2.trans ((Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num [sieveDelta] : 4 * sieveDelta ^ 2 ≤ 3)).trans_eq (Real.rpow_natCast N 3))
  calc
    _ ≤ ∑ _q ∈ rhoSieveCarrier N, N ^ (1 / (10 : ℝ) ^ 18) := sum_le_sum hnorm
    _ = ((rhoSieveCarrier N).card : ℝ) * N ^ (1 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (4 * sieveDelta ^ 2) * N ^ (1 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := (Real.rpow_add hN0 _ _).symm

theorem canonicalRhoUnitPrefixError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (ht : t ∈ Icc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)) :
    ‖canonicalWeightedUnitPrefix A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t‖ ≤ N ^ (49 / 50 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have htt := mem_Icc.mp ht
  have hNX : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt.2).trans (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  unfold canonicalWeightedUnitPrefix
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ rhoSieveCarrier N, ‖actualRhoCoefficient A N q‖ * N ^ (974 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul]
      have hh := rhoSieveCarrier_bounds hN1 hq
      exact mul_le_mul_of_nonneg_left (canonicalRetainedUnitPrefixError_bound_M26 A e hD hN q _ t
        hh.1 hh.2 hNX htt.1 htN) (norm_nonneg _)
    _ = (∑ q ∈ rhoSieveCarrier N, ‖actualRhoCoefficient A N q‖) * N ^ (974 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) := by rw [sum_mul]
    _ ≤ N ^ (4 * sieveDelta ^ 2 + 1 / (10 : ℝ) ^ 18) * N ^ (974 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right (actualRhoCoefficient_l1_M26 A hN) (by positivity)
    _ = N ^ (974 / 1000 + 2 * sieveDelta + 4 * sieveDelta ^ 2 + 2 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])

end

end Erdos287.PairPrimeMoment
