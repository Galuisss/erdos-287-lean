import Erdos287.ClassicalDI.SieveModel.MainTerm
import Erdos287.ClassicalDI.Threshold.CommonScale
import Erdos287.PairPrimeMoment.Normalization

namespace Erdos287.ClassicalDI.Moments145.PairMain

noncomputable section

open Real SinglePrimeMoment ZeroMomentMellin LinearSieve PairPrimeMoment

attribute [local irreducible] sieveDimension M0

theorem preSieveModulus_le_smallPrimeScale (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) ≤
      exp ((log N) ^ (1 / 3 : ℝ)) := by
  let W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus
  let B : ℝ := 10 ^ 100 * A.modulus * W * sieveDimension
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast preSieveModulus_pos _ _
  have hW0 : (0 : ℝ) < W := by linarith
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hbig : (1 : ℝ) ≤ 10 ^ 100 := by norm_num
  have hBW : (W : ℝ) ≤ B := by
    have hDk := mul_le_mul hD1 hk1 (by norm_num) (by positivity)
    have hc := mul_le_mul hbig hDk (by norm_num) (by positivity)
    have hp := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ W)
    dsimp [B]
    nlinarith
  have hB0 : 0 < B := hW0.trans_le hBW
  have hB1 : 0 ≤ log B := log_nonneg (hW1.trans hBW)
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hlog2 : 0 ≤ log (2 + log N) := log_nonneg (by linarith)
  have hcoef : 1 ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  have hcommon := Threshold.common_scale_preSieve A.modulus_pos hD hN
  have hsp : 0 ≤ log Threshold.spectralConstant := Real.log_nonneg Threshold.one_le_spectralConstant
  change (2 : ℝ) ^ (sieveDimension ^ 8 + 4) *
    (log B + log Threshold.spectralConstant + log (2 + log N)) ≤ (log N) ^ (1 / 1000 : ℝ) at hcommon
  have hroot : log B ≤ (log N) ^ (1 / 1000 : ℝ) := by
    have hm := mul_nonneg (sub_nonneg.mpr hcoef) (add_nonneg (add_nonneg hB1 hsp) hlog2)
    nlinarith
  have hlogW : log (W : ℝ) ≤ (log N) ^ (1 / 3 : ℝ) :=
    (log_le_log hW0 hBW).trans (hroot.trans
      (rpow_le_rpow_of_exponent_le hv (by norm_num)))
  have hexp := Real.exp_le_exp.mpr hlogW
  rwa [exp_log hW0] at hexp

theorem preSieve_primeFactors_le_rho (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {p : ℕ}
    (hp : p ∈ (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).primeFactors) :
    p ≤ rhoPrimeCutoff N := by
  apply Nat.le_floor
  have hpW : p ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus :=
    Nat.le_of_dvd (preSieveModulus_pos _ _) (Nat.dvd_of_mem_primeFactors hp)
  exact (by exact_mod_cast hpW : (p : ℝ) ≤
    preSieveModulus (preSieveCutoff sieveDimension) A.modulus).trans
    (preSieveModulus_le_smallPrimeScale A hD hN)

theorem normalized_survivalProduct_bound_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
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
  have hy : 2 ≤ y := (rhoPrimeCutoff_bounds_M26 (Threshold.legacy_quarter_le hN)).1
  have hylarge : (10 : ℝ) ^ 12 ≤ y := by exact_mod_cast (rhoPrimeCutoff_large_M26 (Threshold.legacy_quarter_le hN)).1
  obtain ⟨hQ0, hQlo, hQhi⟩ := lastSiftingPrime_log_M26 (Threshold.legacy_quarter_le hN)
  have hv := log_scale_lower_M26 (Threshold.legacy_quarter_le hN)
  have hlog : (10 : ℝ) ^ 12 ≤ Real.log Q := by dsimp [Q]; nlinarith only [hQlo, hv]
  have hlog0 : 0 < Real.log Q := (by norm_num : (0 : ℝ) < 10 ^ 12).trans_le hlog
  have hM := Mertens.normalized_preSieved_twoStageProduct_error hy (rhoPrimeCutoff_le_last_M26 (Threshold.legacy_quarter_le hN))
    (by dsimp [Q] at *; linarith) (preSieveModulus_pos U A.modulus)
    (fun p hp ↦ preSieve_primeFactors_le_rho A hD hN hp)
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
    (1 + momentError) * (4 * Real.exp (-Real.eulerMascheroniConstant) * (1 + 1 / 1000000 : ℝ)) *
      (upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6) ≤
        2 / bs + 3 / 10000 := by
  have hF : 4 * Real.exp (-Real.eulerMascheroniConstant) *
      upperLinearSieveFunction (4 * bs) = 2 / bs := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [bs])
      (by norm_num [bs]), Real.exp_neg]
    norm_num [bs]
    field_simp
    norm_num
  have hγ : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hγ0 := (Real.exp_pos (-Real.eulerMascheroniConstant)).le
  norm_num [momentError]
  nlinarith only [hF, hγ, hγ0]


end

end Erdos287.ClassicalDI.Moments145.PairMain
