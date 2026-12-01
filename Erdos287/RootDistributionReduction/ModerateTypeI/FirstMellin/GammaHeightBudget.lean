import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaHeight
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SupportedAux
import Erdos287.RootDistributionReduction.ModerateTypeI.SourceWF

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff
  gammaBeyondBVAuxCarrier actualAuxiliaryRootMass

 theorem typeIPairDyadicPrimeModulus_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hA : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (auxBlock mainBlock : ℕ)
    (hc : DispersionExponents.CommonRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    (typeIPairDyadicPrimeModulus A e auxBlock mainBlock : ℝ) ≤ N ^ (11 / 20 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hx1 := (one_lt_of_M26_quarter_le hN).trans_le hNx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hF : (gammaAuxModulus A e 1 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    simpa only [gammaAuxModulus, combinedBVModulus, mul_one, Nat.cast_mul] using
      (slope_preSieve_tiny_M26 A hA hN (e (.inl 0)))
  have h4 : (4 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hh := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
    simp only [pow_one] at hh
    have hl := one_le_log_of_M26_quarter_le hN
    exact (by linarith only [hl] : (4 : ℝ) ≤ 100 * Real.log N).trans hh
  have he : dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock ≤ 541 / 1000 := by
    have hθ := hc.theta_le
    have hξ := hc.xi_upper
    simp only [DispersionExponents.level] at hξ
    linarith only [hθ, hξ]
  have hQ : (2 : ℝ) ^ auxBlock * (2 : ℝ) ^ mainBlock ≤
      N ^ ((1 + 2 / (10 : ℝ) ^ 18) * (541 / 1000 : ℝ)) := by
    calc
      _ = x ^ (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock) := by
        rw [Real.rpow_add hx0, rpow_dyadicLabelExponent hx1, rpow_dyadicLabelExponent hx1]
      _ ≤ x ^ (541 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le he
      _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (541 / 1000 : ℝ) :=
        Real.rpow_le_rpow hx0.le hxN (by norm_num)
      _ = _ := (Real.rpow_mul hN0.le _ _).symm
  calc
    _ = 4 * (gammaAuxModulus A e 1 : ℝ) * ((2 : ℝ) ^ auxBlock * (2 : ℝ) ^ mainBlock) := by
      rw [typeIPairDyadicPrimeModulus_eq_scale]
      ring
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
        N ^ ((1 + 2 / (10 : ℝ) ^ 18) * (541 / 1000 : ℝ)) :=
      mul_le_mul (mul_le_mul h4 hF (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)) hQ
        (by positivity) (by positivity)
    _ = N ^ (2 / (10 : ℝ) ^ 18 + (1 + 2 / (10 : ℝ) ^ 18) * (541 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

 theorem typeIPairDyadicFirstHeight_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hA : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hM : 1 ≤ M) (auxBlock mainBlock : ℕ)
    (hc : DispersionExponents.CommonRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    typeIPairDyadicFirstHeight A e N M auxBlock mainBlock ≤ N ^ (3 / 5 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hh := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
    simp only [pow_one] at hh
    have hl := one_le_log_of_M26_quarter_le hN
    exact (by linarith only [hl] : (2 : ℝ) ≤ 100 * Real.log N).trans hh
  have hQ := typeIPairDyadicPrimeModulus_budget_M26 A e hA hN hNx hxN auxBlock mainBlock hc
  have hmax : max 1 ((typeIPairDyadicPrimeModulus A e auxBlock mainBlock : ℝ) / M) ≤ N ^ (11 / 20 : ℝ) := by
    apply max_le (Real.one_le_rpow hN1 (by norm_num))
    exact (div_le_self (Nat.cast_nonneg _) hM).trans hQ
  unfold typeIPairDyadicFirstHeight typeIPowerHeight
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) *
        N ^ (11 / 20 : ℝ) := by gcongr
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) + 11 / 20) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end

end Erdos287.PairPrimeMoment
