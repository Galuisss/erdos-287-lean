import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.UnitRootGRH

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open Finset SinglePrimeMoment SieveModel
open Erdos287.PairPrimeMoment (unitMangoldtWindow rootUnitMangoldtWindow
  unitMangoldtWindow_error_le_primeError rootPsiWindow_error_le_primeError
  rootMangoldtWindow_unit_center)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem constant_le_omega (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N C : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hC : C ≤ 10 ^ 100) :
    C ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  apply hC.trans
  apply le_trans _ (Dispersion.fixedTemplateBase_le_omega A hD hN)
  calc
    (10 : ℝ) ^ 100 = 10 ^ 100 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

theorem constant_le_small_power (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N C : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hC : C ≤ 10 ^ 100) :
    C ≤ N ^ (1 / 1000 : ℝ) :=
  (constant_le_omega A hD hN hC).trans
    (Real.rpow_le_rpow_of_exponent_le
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num))

theorem primeProgressionError_endpoint_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N T : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N ^ (1001 / 1000 : ℝ)) :
    primeProgressionError T ≤ N ^ (972 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hconst := constant_le_small_power A hD hN (by norm_num : (40000000000000 : ℝ) ≤ 10 ^ 100)
  have hlogT : Real.log T ≤ 2 * Real.log N := by
    have ht := Real.log_le_log (by linarith : 0 < T) hTN
    rw [Real.log_rpow hN0] at ht
    nlinarith
  have hlogs : (1 + Real.log T) ^ 2 ≤ 4 * (1 + Real.log N) ^ 2 := by
    have ht := Real.log_nonneg hT
    nlinarith [sq_nonneg (2 * (1 + Real.log N) - (1 + Real.log T)),
      mul_nonneg (show 0 ≤ 2 * (1 + Real.log N) - (1 + Real.log T) by linarith)
        (show 0 ≤ 2 * (1 + Real.log N) + (1 + Real.log T) by linarith)]
  have hpow : T ^ (31 / 32 : ℝ) ≤ N ^ (970 / 1000 : ℝ) := by
    calc
      _ ≤ (N ^ (1001 / 1000 : ℝ)) ^ (31 / 32 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hTN (by norm_num)
      _ = N ^ ((1001 / 1000 : ℝ) * (31 / 32)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hlogbudget : (1 + Real.log N) ^ 2 ≤ N ^ (1 / 1000 : ℝ) := by
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + Real.log N)
      (by have := Erdos287.sieveDimension_ge_26; omega : 2 ≤ 2 * (Erdos287.sieveDimension - 1))).trans
        (zeroMoment_logarithmic_loss (Threshold.legacy_quarter_le hN))
  calc
    _ ≤ 10000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := primeProgressionError_le hT
    _ ≤ 40000000000000 * N ^ (970 / 1000 : ℝ) * (1 + Real.log N) ^ 2 := by
      nlinarith [mul_le_mul hpow hlogs (sq_nonneg _) (by positivity : 0 ≤ N ^ (970 / 1000 : ℝ))]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (970 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hconst (by positivity)) hlogbudget (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num


theorem canonical_prime_modulus_le_small_power_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {aux q : ℕ}
    (haux : (aux : ℝ) ≤ N ^ (2 * δ)) (hq : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) :
    ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) : ℕ) : ℝ) ≤
        N ^ (11 / 20 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hscale : (A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
    simpa only [SieveModel.modulus, SieveModel.preCutoff] using
      Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  calc
    _ = ((A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) * aux * q := by
      push_cast
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * δ) * N ^ (27 / 50 : ℝ) := by gcongr
    _ = N ^ (1 / (10 : ℝ) ^ 18 + 2 * δ + 27 / 50) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])
theorem unitMangoldtWindow_scale_error_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ) [NeZero q]
    (hq : (q : ℝ) ≤ N ^ (11 / 20 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |unitMangoldtWindow q X Y - ((Y : ℝ) - X)| ≤ N ^ (973 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hqX : q ≤ X := by
    exact_mod_cast hq.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans hNX))
  have hexp : Real.exp 128 ≤ (X : ℝ) := by
    have hv := Erdos287.PairPrimeMoment.log_scale_lower_M26 (Threshold.legacy_quarter_le hN)
    exact ((Real.le_log_iff_exp_le hN0).mp (by linarith only [hv] : (128 : ℝ) ≤ Real.log N)).trans hNX
  have hbound := unitMangoldtWindow_error_le_primeError q X Y hXY hexp hqX
  have hEndpoint (T : ℕ) (hNT : N ≤ (T : ℝ)) (hTN : (T : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
      primeProgressionError T ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M0 A hD hN (hN1.trans hNT)
      (hTN.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  have h₁ := hEndpoint X hNX ((show (X : ℝ) ≤ Y by exact_mod_cast hXY).trans hYN)
  have h₂ := hEndpoint Y (hNX.trans (by exact_mod_cast hXY)) hYN
  have hc : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (constant_le_small_power A hD hN (by norm_num : (40000000000000 : ℝ) ≤ 10 ^ 100))
  apply hbound.trans
  calc
    _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith only [h₁, h₂]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num

theorem primeProgressionError_sum_scale_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (X Y : ℕ)
    (hNX : N ≤ X) (hXY : X ≤ Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    primeProgressionError X + primeProgressionError Y ≤ N ^ (973 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hEndpoint (T : ℕ) (hNT : N ≤ (T : ℝ)) (hTN : (T : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
      primeProgressionError T ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M0 A hD hN (hN1.trans hNT)
      (hTN.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  have h₁ := hEndpoint X hNX ((show (X : ℝ) ≤ Y by exact_mod_cast hXY).trans hYN)
  have h₂ := hEndpoint Y (hNX.trans (by exact_mod_cast hXY)) hYN
  have hc : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (constant_le_small_power A hD hN (by norm_num : (40000000000000 : ℝ) ≤ 10 ^ 100))
  calc
    _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith only [h₁, h₂]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num


theorem rootUnitMangoldtWindow_bound_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q c X Y : ℕ) [NeZero q] (hc : c.Coprime q)
    (hq : (q : ℝ) ≤ N ^ (11 / 20 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |rootUnitMangoldtWindow q c X Y| ≤ N ^ (974 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hqX : q ≤ X := by
    exact_mod_cast hq.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans hNX))
  have hexp : Real.exp 128 ≤ (X : ℝ) := by
    have hv := Erdos287.PairPrimeMoment.log_scale_lower_M26 (Threshold.legacy_quarter_le hN)
    exact ((Real.le_log_iff_exp_le hN0).mp (by linarith only [hv] : (128 : ℝ) ≤ Real.log N)).trans hNX
  have hpsi := (rootPsiWindow_error_le_primeError q c X Y hc hexp hqX hXY).trans
    (primeProgressionError_sum_scale_M0 A hD hN X Y hNX hXY hYN)
  have hprincipal := unitMangoldtWindow_scale_error_M0 A hD hN q X Y hq hNX hXY hYN
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdiv : |(unitMangoldtWindow q X Y - ((Y : ℝ) - X)) / (q.totient : ℝ)| ≤ N ^ (973 / 1000 : ℝ) := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hφ)]
    exact (div_le_self (abs_nonneg _) hφ).trans hprincipal
  have he := rootMangoldtWindow_unit_center q c X Y
  have hid : rootUnitMangoldtWindow q c X Y =
      ((∑ m ∈ Ioc X Y, if (c : ZMod q) = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) -
        ((Y : ℝ) - X) / q.totient) - (unitMangoldtWindow q X Y - ((Y : ℝ) - X)) / (q.totient : ℝ) := by
    linarith only [he]
  rw [hid]
  apply (abs_sub _ _).trans
  have htwo : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (constant_le_small_power A hD hN (by norm_num : (40000000000000 : ℝ) ≤ 10 ^ 100))
  calc
    _ ≤ 2 * N ^ (973 / 1000 : ℝ) := by linarith only [hpsi, hdiv]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (973 / 1000 : ℝ) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num


end
end Erdos287.ClassicalDI.NonSpectral
