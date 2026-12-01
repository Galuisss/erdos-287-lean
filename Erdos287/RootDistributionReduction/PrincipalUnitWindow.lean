import Erdos287.RootDistributionReduction.PrincipalUnitCenter
import Erdos287.RootDistributionReduction.Endpoints
import Erdos287.SinglePrimeMoment.Budget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment

theorem unitMangoldtWindow_error_le_primeError (q L R : ℕ) [NeZero q]
    (hLR : L ≤ R) (hL : Real.exp 128 ≤ (L : ℝ)) (hq : q ≤ L) :
    |unitMangoldtWindow q L R - ((R : ℝ) - L)| ≤
      primeProgressionError L + primeProgressionError R := by
  have hR : Real.exp 128 ≤ (R : ℝ) := hL.trans (by exact_mod_cast hLR)
  have hbound (T : ℕ) (hT : Real.exp 128 ≤ (T : ℝ)) (hqT : q ≤ T) :
      |unitMangoldtPrefix q T - (T : ℝ)| ≤ primeProgressionError T := by
    have hh := unitMangoldtPrefix_error q hT (by exact_mod_cast hqT)
    rw [Nat.floor_natCast] at hh
    apply hh.trans
    unfold primeProgressionError
    have hT1 : (1 : ℝ) ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 128)).trans hT
    have hlog := Real.log_nonneg hT1
    have he : 0 ≤ 2 * Real.sqrt (T : ℝ) * Real.log T := by positivity
    linarith only [he]
  have he : unitMangoldtWindow q L R - ((R : ℝ) - L) =
      (unitMangoldtPrefix q R - (R : ℝ)) - (unitMangoldtPrefix q L - (L : ℝ)) := by
    rw [unitMangoldtWindow_eq_sub q hLR]
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hbound R hR (hq.trans hLR)) (hbound L hL hq)).trans_eq (by ring))

attribute [local irreducible] sieveDimension M26

theorem canonical_prime_modulus_le_small_power_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {aux q : ℕ}
    (haux : (aux : ℝ) ≤ N ^ (2 * sieveDelta)) (hq : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) :
    ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) : ℕ) : ℝ) ≤
        N ^ (11 / 20 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hAi : (A.primeSlopes (e (.inl 0)) : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hfixed := fixed_scale_tiny_M26 A hD hN
  have hscale : (A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
    have hm := mul_le_mul_of_nonneg_right hAi
      (show (0 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus from Nat.cast_nonneg _)
    have hm' := mul_le_mul_of_nonneg_left hk
      (show (0 : ℝ) ≤ (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus by positivity)
    have hDW0 : (0 : ℝ) ≤ (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by positivity
    nlinarith only [hm, hm', hfixed, hDW0]
  calc
    _ = ((A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) * aux * q := by
      push_cast
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * sieveDelta) * N ^ (27 / 50 : ℝ) := by gcongr
    _ = N ^ (1 / (10 : ℝ) ^ 18 + 2 * sieveDelta + 27 / 50) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])

theorem unitMangoldtWindow_primeForm_error_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (q L R : ℕ) [NeZero q]
    (hq : (q : ℝ) ≤ N ^ (11 / 20 : ℝ)) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) :
    |unitMangoldtWindow q (A.primeForm i L) (A.primeForm i R) -
      ((A.primeForm i R : ℝ) - A.primeForm i L)| ≤ N ^ (973 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hforms : A.primeForm i L ≤ A.primeForm i R := by
    change A.primeSlopes i * L + 1 ≤ A.primeSlopes i * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hNL' : N ≤ (A.primeForm i L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A i L).le)
  have hqL : q ≤ A.primeForm i L := by
    exact_mod_cast hq.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans hNL'))
  have hexp : Real.exp 128 ≤ (A.primeForm i L : ℝ) := by
    have hv := log_scale_lower_M26 hN
    exact ((Real.le_log_iff_exp_le hN0).mp (by linarith only [hv] : (128 : ℝ) ≤ Real.log N)).trans hNL'
  have hbound := unitMangoldtWindow_error_le_primeError q _ _ hforms hexp hqL
  have hEndpoint (T : ℕ) (hTN : (T : ℝ) ≤ 10 * N) : primeProgressionError (A.primeForm i T) ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M26 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i T by have h := primeForm_gt_variable A i T; omega))
      ((primeForm_endpoint_bounds_M26 A hD hN i hTN).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  apply hbound.trans
  have h₁ := hEndpoint L ((by exact_mod_cast hLR : (L : ℝ) ≤ R).trans hRN)
  have h₂ := hEndpoint R hRN
  have hc : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  calc
    _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith only [h₁, h₂]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num

theorem unitMangoldtWindow_scale_error_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ) [NeZero q]
    (hq : (q : ℝ) ≤ N ^ (11 / 20 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |unitMangoldtWindow q X Y - ((Y : ℝ) - X)| ≤ N ^ (973 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hqX : q ≤ X := by
    exact_mod_cast hq.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans hNX))
  have hexp : Real.exp 128 ≤ (X : ℝ) := by
    have hv := log_scale_lower_M26 hN
    exact ((Real.le_log_iff_exp_le hN0).mp (by linarith only [hv] : (128 : ℝ) ≤ Real.log N)).trans hNX
  have hbound := unitMangoldtWindow_error_le_primeError q X Y hXY hexp hqX
  have hEndpoint (T : ℕ) (hNT : N ≤ (T : ℝ)) (hTN : (T : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
      primeProgressionError T ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M26 A hD hN (hN1.trans hNT)
      (hTN.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  have h₁ := hEndpoint X hNX ((show (X : ℝ) ≤ Y by exact_mod_cast hXY).trans hYN)
  have h₂ := hEndpoint Y (hNX.trans (by exact_mod_cast hXY)) hYN
  have hc : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  apply hbound.trans
  calc
    _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith only [h₁, h₂]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num

theorem primeProgressionError_sum_scale_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (X Y : ℕ)
    (hNX : N ≤ X) (hXY : X ≤ Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    primeProgressionError X + primeProgressionError Y ≤ N ^ (973 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hEndpoint (T : ℕ) (hNT : N ≤ (T : ℝ)) (hTN : (T : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
      primeProgressionError T ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M26 A hD hN (hN1.trans hNT)
      (hTN.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  have h₁ := hEndpoint X hNX ((show (X : ℝ) ≤ Y by exact_mod_cast hXY).trans hYN)
  have h₂ := hEndpoint Y (hNX.trans (by exact_mod_cast hXY)) hYN
  have hc : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  calc
    _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith only [h₁, h₂]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num

end

end Erdos287.PairPrimeMoment
