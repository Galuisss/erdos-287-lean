import Erdos287.PairPrimeMoment.Scales

namespace Erdos287.PairPrimeMoment

noncomputable section

open Real SinglePrimeMoment ZeroMomentMellin KernelIntegrals LinearSieve

def pairReference (A : IntegerTemplate sieveDimension) (N : ℝ) (L R : ℕ) : ℝ :=
  ((R : ℝ) - L) * sieveSmoothL /
    zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N

attribute [local irreducible] sieveDimension M26

theorem normalized_survivalProduct_bound_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (frozenPrimeProductR (preSieveCutoff sieveDimension) A.modulus * Real.log N) *
      Mertens.preSievedPrimeProduct (rhoPrimeCutoff N) (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) *
        Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) ≤
      4 * Real.exp (-Real.eulerMascheroniConstant) * (1 + 1 / 1000000 : ℝ) := by
  let U := preSieveCutoff sieveDimension
  let W := preSieveModulus U A.modulus
  let y := rhoPrimeCutoff N
  let Q := lastSiftingPrime N
  let v := Real.log N
  let B := frozenPrimeProductR U A.modulus *
    (Mertens.preSievedPrimeProduct y W * Mertens.sieveIntervalProduct y Q)
  have hy : 2 ≤ y := (rhoPrimeCutoff_bounds_M26 hN).1
  have hylarge : (10 : ℝ) ^ 12 ≤ y := by exact_mod_cast (rhoPrimeCutoff_large_M26 hN).1
  obtain ⟨hQ0, hQlo, hQhi⟩ := lastSiftingPrime_log_M26 hN
  have hv := log_scale_lower_M26 hN
  have hlog : (10 : ℝ) ^ 12 ≤ Real.log Q := by dsimp [Q]; nlinarith only [hQlo, hv]
  have hlog0 : 0 < Real.log Q := (by norm_num : (0 : ℝ) < 10 ^ 12).trans_le hlog
  have hM := Mertens.normalized_preSieved_twoStageProduct_error hy (rhoPrimeCutoff_le_last_M26 hN)
    (by dsimp [Q] at *; linarith) (preSieveModulus_pos U A.modulus)
    (fun p hp ↦ Mertens.preSieve_primeFactors_le_smallPrimeCutoff_M26 A hD hN hp)
  rw [← frozenPrimeProductR_totient] at hM
  have hMupper : Real.exp Real.eulerMascheroniConstant * Real.log Q * B ≤ 1 + 1 / 10000000 := by
    have ht := (abs_le.mp hM).2
    have h1 : 40 / Real.log Q ≤ 40 / (10 : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog
    have h2 : 4 / (y : ℝ) ≤ 4 / (10 : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hylarge
    dsimp [B, Q, y, W, U] at *
    nlinarith only [ht, h1, h2]
  have hB0 : 0 ≤ B := mul_nonneg (frozenPrimeProductR_pos _ _).le
    (mul_nonneg (preSievedPrimeProduct_pos _ _).le (Mertens.sieveIntervalProduct_pos hy).le)
  have hcancel : Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hBupper : Real.log Q * B ≤ Real.exp (-Real.eulerMascheroniConstant) * (1 + 1 / 10000000) := by
    have ht := mul_le_mul_of_nonneg_left hMupper (Real.exp_pos (-Real.eulerMascheroniConstant)).le
    have heq : Real.exp (-Real.eulerMascheroniConstant) * (Real.exp Real.eulerMascheroniConstant * Real.log Q * B) =
        Real.log Q * B := by
      calc
        _ = (Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant) * (Real.log Q * B) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [heq] at ht
    exact ht
  have hvlog : v ≤ 4 * (1 + 1 / 10000000) * Real.log Q := by
    change v / 4 - 1 ≤ Real.log Q at hQlo
    nlinarith only [hQlo, hlog]
  have ht1 := mul_le_mul_of_nonneg_right hvlog hB0
  have ht2 := mul_le_mul_of_nonneg_left hBupper (by norm_num : (0 : ℝ) ≤ 4 * (1 + 1 / 10000000))
  have heq : (frozenPrimeProductR U A.modulus * v) * Mertens.preSievedPrimeProduct y W *
      Mertens.sieveIntervalProduct y Q = v * B := by dsimp [B]; ring
  rw [heq]
  calc
    _ ≤ 4 * (1 + 1 / 10000000) * (Real.log Q * B) := by nlinarith only [ht1]
    _ ≤ 4 * (1 + 1 / 10000000) * (Real.exp (-Real.eulerMascheroniConstant) * (1 + 1 / 10000000)) := ht2
    _ ≤ _ := by nlinarith [Real.exp_pos (-Real.eulerMascheroniConstant)]

theorem calibrated_pair_coefficient_budget :
    (1 + momentRelativeError) * (4 * Real.exp (-Real.eulerMascheroniConstant) * (1 + 1 / 1000000 : ℝ)) *
      (upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6) ≤
        20000 / 5399 + 3 / 10000 := by
  have hF : 4 * Real.exp (-Real.eulerMascheroniConstant) *
      upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) = 20000 / 5399 := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [DispersionExponents.sieveLevel])
      (by norm_num [DispersionExponents.sieveLevel]), Real.exp_neg]
    norm_num [DispersionExponents.sieveLevel]
    field_simp
    norm_num
  have hγ : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hγ0 := (Real.exp_pos (-Real.eulerMascheroniConstant)).le
  norm_num [momentRelativeError]
  nlinarith only [hF, hγ, hγ0]

theorem smallJointReference_twoStage_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hLR : L ≤ R) :
    (1 + momentRelativeError) * smallJointPrimeReference A e N L R *
      Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
        (upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6) ≤
      (20000 / 5399 + 3 / 10000 : ℝ) * pairReference A N L R := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hX : 0 ≤ (R : ℝ) - L := sub_nonneg.mpr (by exact_mod_cast hLR)
  have hZ : 0 ≤ pairReference A N L R := div_nonneg (mul_nonneg hX sieveSmoothL_pos.le)
    (zeroMomentNormalizationR_pos _ _ _ hN1).le
  have hF : 0 ≤ upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6 := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [DispersionExponents.sieveLevel])
      (by norm_num [DispersionExponents.sieveLevel])]
    norm_num [DispersionExponents.sieveLevel]
    positivity
  have hb := normalized_survivalProduct_bound_M26 A hD hN
  have ht := mul_le_mul_of_nonneg_left hb (by norm_num [momentRelativeError] : (0 : ℝ) ≤ 1 + momentRelativeError)
  have ht' := mul_le_mul_of_nonneg_right ht hF
  have hc := mul_le_mul_of_nonneg_right (ht'.trans calibrated_pair_coefficient_budget) hZ
  rw [smallJointPrimeReference_eq_zeroNormalization A e hN1]
  convert hc using 1 <;> unfold pairReference <;> ring

end

end Erdos287.PairPrimeMoment
