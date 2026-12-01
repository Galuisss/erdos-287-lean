import Erdos287.RootDistributionReduction.MangoldtReduction

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients KernelIntegrals ZeroMomentMellin

attribute [local irreducible] sieveDimension M26

theorem powerSaving_error_le_pairReference_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L)
    {β : ℝ} (hβ : β + 1 / 500 ≤ 1) :
    N ^ β ≤ (1 / 1000000 : ℝ) * pairReference A N L R := by
  let norm := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let K := (sieveDimension : ℝ) ^ (4 * sieveDimension)
  let X := (R : ℝ) - L
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hN
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ hN1
  have hK : 0 < K := pow_pos (by exact_mod_cast sieveDimension_pos) _
  have hmass : 1 ≤ K * sieveSmoothL := by
    simpa only [mul_comm] using (div_le_iff₀ hK).mp sieveSmoothL_lower_bound
  have hnorm_le := zeroMomentNormalizationR_le sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1
  have hfixed := sieve_zeroMoment_fixed_loss_M26 A hD hN
  have hnormFixed : (1000000000 : ℝ) * norm * K ≤ N ^ (1 / 500 : ℝ) := by
    calc
      _ ≤ 1000000000 * ((preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) * (Real.log N) ^ sieveDimension) * K := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hK.le
      _ = _ := by dsimp [K]; ring
      _ ≤ _ := hfixed
  have hpow : N ^ β * N ^ (1 / 500 : ℝ) ≤ N := by
    rw [← Real.rpow_add hN0]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le hβ).trans_eq (Real.rpow_one N)
  have hpay : N ^ β * norm * K ≤ N / 1000000000 := by
    have hh := mul_le_mul_of_nonneg_left hnormFixed (Real.rpow_nonneg hN0.le β)
    nlinarith only [hh, hpow]
  have hpayX : N ^ β * norm * K ≤ (1 / 1000000 : ℝ) * X := by
    dsimp [X]
    nlinarith only [hpay, hwindow]
  have hpaid : N ^ β * norm ≤ (1 / 1000000 : ℝ) * X * sieveSmoothL := by
    calc
      _ ≤ (N ^ β * norm) * (K * sieveSmoothL) := le_mul_of_one_le_right (by positivity) hmass
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hpayX sieveSmoothL_pos.le
        nlinarith only [hh]
  calc
    _ ≤ ((1 / 1000000 : ℝ) * X * sieveSmoothL) / norm := (le_div_iff₀ hnorm).mpr hpaid
    _ = _ := by unfold pairReference; dsimp [X, norm]; ring

/-- The normalized-Mangoldt functional has a concrete reserve for the complete prime-power correction. -/
theorem prime_distribution_budget_of_mangoldt_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L)
    (hMangoldt : |mangoldtDistributionRemainder A e N hN L R| ≤ (9 / 1000000 : ℝ) * pairReference A N L R) :
    |distributionRemainder A e N hN L R| ≤ momentRelativeError * pairReference A N L R := by
  have hpp := (mangoldtDistributionRemainder_prime_error_M26 A e hD hN L R hNL hRN).trans
    (powerSaving_error_le_pairReference_M26 A hD hN L R hwindow (by norm_num : (99 / 100 : ℝ) + 1 / 500 ≤ 1))
  calc
    _ = |mangoldtDistributionRemainder A e N hN L R -
        (mangoldtDistributionRemainder A e N hN L R - distributionRemainder A e N hN L R)| := by congr 1; ring
    _ ≤ |mangoldtDistributionRemainder A e N hN L R| +
        |mangoldtDistributionRemainder A e N hN L R - distributionRemainder A e N hN L R| := abs_sub _ _
    _ ≤ (9 / 1000000 : ℝ) * pairReference A N L R + (1 / 1000000 : ℝ) * pairReference A N L R := add_le_add hMangoldt hpp
    _ = _ := by unfold momentRelativeError; ring

end

end Erdos287.PairPrimeMoment
