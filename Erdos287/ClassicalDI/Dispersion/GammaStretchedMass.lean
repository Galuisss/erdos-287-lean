import Erdos287.ClassicalDI.Dispersion.GammaMass
import Erdos287.ClassicalDI.Threshold.RootBudget

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

theorem dyadic_card_polylog {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, (m : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices S).card : ℝ) ≤ 100 * Real.log N := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hNpow : N ≤ N ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast N 10]
    exact (Real.rpow_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hh := dyadicCount_budget_M26 ((Threshold.legacy_quarter_le hN).trans hNpow)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hc : ((dyadicSlices S).card : ℝ) ≤ dyadicCount (N ^ (10 : ℕ)) := by
    exact_mod_cast GammaCount.dyadicSlices_card_le_count S hS
  have hv := Real.log_nonneg hN1
  exact (hc.trans hh).trans (by nlinarith only [hv])

theorem actual_gamma_index_mass_with_one_polylog {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] (L R t : ℕ)
    (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    (∑ u : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u‖) *
      (∑ _mainBlock ∈ dyadicSlices (largeGammaCarrier N),
      ∑ _auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        (1 + GammaCount.hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock)) ≤
          (100 * Real.log N) ^ (4 * 10 ^ 18 + 13 : ℕ) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hv := Threshold.one_le_log_of_quarter_le hN
  let Main := largeGammaCarrier N
  let Aux := retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support
  let Prime := Ioc (A.primeForm (e (.inl 0)) L) t
  let B := 100 * Real.log N
  have hB : 2 ≤ B := by dsimp [B]; linarith
  have hp (r : ℝ) (hr : r ≤ 10) : N ^ r ≤ N ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast N 10]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hr
  have hm : ∀ q ∈ Main, (q : ℝ) ≤ N ^ (10 : ℕ) := fun q hq =>
    (largeGammaCarrier_bounds hN0 hq).2.trans (hp _ (by norm_num [bs, δ]))
  have ha : ∀ a ∈ Aux, (a : ℝ) ≤ N ^ (10 : ℕ) := fun a haux =>
    (retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) haux).2.trans
      (hp _ (by norm_num [δ]))
  have hpr : ∀ m ∈ Prime, (m : ℝ) ≤ N ^ (10 : ℕ) := by
    intro m hmem
    have hmr : (m : ℝ) ≤ A.primeForm (e (.inl 0)) R := by exact_mod_cast (mem_Ioc.mp hmem).2.trans htt
    exact hmr.trans ((primeForm_endpoint_bounds A hD hN _ hRN).trans (hp _ (by norm_num)))
  have hmc := dyadic_card_polylog hN Main hm
  have hac := dyadic_card_polylog hN Aux ha
  have hpc := dyadic_card_polylog hN Prime hpr
  have hcount : (∑ _m ∈ dyadicSlices Main, ∑ _a ∈ dyadicSlices Aux, ∑ _p ∈ dyadicSlices Prime, (1 : ℝ)) ≤ B ^ 3 := by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ B * (B * B) := by gcongr
      _ = _ := by ring
  have hHB := GammaCount.dyadic_hb_triple_mass_polylog (Threshold.legacy_quarter_le hN) Main Aux Prime hm ha hpr
  have hmass : (∑ _m ∈ dyadicSlices Main, ∑ _a ∈ dyadicSlices Aux, ∑ p ∈ dyadicSlices Prime,
      (1 + GammaCount.hbAbsoluteMass Prime p)) ≤ B ^ 13 := by
    simp only [sum_add_distrib]
    calc
      _ ≤ B ^ 3 + B ^ 12 := add_le_add hcount hHB
      _ ≤ B ^ 12 + B ^ 12 := add_le_add (pow_le_pow_right₀ (by linarith : 1 ≤ B) (by norm_num : 3 ≤ 12)) le_rfl
      _ = 2 * B ^ 12 := by ring
      _ ≤ B * B ^ 12 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring
  apply (mul_le_mul (GammaCount.actual_family_l1_polylog hN) hmass
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun p _ =>
      add_nonneg zero_le_one (GammaCount.hbAbsoluteMass_nonneg _ p))))) (by positivity)).trans_eq
  rw [pow_add]

 theorem gamma_polylog_le_rootPrefactor (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (100 * Real.log N) ^ (4 * 10 ^ 18 + 13 : ℕ) ≤ Threshold.rootPrefactor A.modulus (Real.log N) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hk : (1000000 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_ge_million
  have hk1 : (1 : ℝ) ≤ sieveDimension := by linarith
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hK : (100 : ℝ) ^ 13 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
    calc
      _ ≤ (1000000 : ℝ) ^ 5 := by norm_num
      _ ≤ (sieveDimension : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hk 5
      _ ≤ _ := pow_le_pow_right₀ hk1 (by have := sieveDimension_ge_million; omega)
  have hV : (Real.log N) ^ (13 : ℕ) ≤ (Real.log N) ^ (sieveDimension + 1) :=
    pow_le_pow_right₀ hv (by have := sieveDimension_ge_million; omega)
  have hDW : (1 : ℝ) ≤ 400000000000 * A.modulus * modulus A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hD1) hW1
  have hextra : (100 * Real.log N) ^ (13 : ℕ) ≤
      400000000000 * A.modulus * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) *
        (Real.log N) ^ (sieveDimension + 1) := by
    rw [mul_pow]
    apply (mul_le_mul hK hV (by positivity) (by positivity)).trans
    have hh := le_mul_of_one_le_left
      (show 0 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ (sieveDimension + 1) by positivity) hDW
    convert hh using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right hextra
    (show 0 ≤ (100 * Real.log N) ^ (4 * 10 ^ 18 : ℕ) by positivity)
  convert hh using 1
  · rw [pow_add]
    ring
  · unfold Threshold.rootPrefactor Threshold.coefficientOrder
    rw [SieveModel.modulus, SieveModel.preCutoff]

 theorem actual_gamma_index_mass_stretched {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] (L R t : ℕ)
    (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    (∑ u : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u‖) *
      (∑ _mainBlock ∈ dyadicSlices (largeGammaCarrier N),
      ∑ _auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        (1 + GammaCount.hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock)) ≤
          Real.exp (12 * (Real.log N) ^ (1 / 100 : ℝ)) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hroot := Threshold.rootPrefactor_pos A.modulus_pos (zero_lt_one.trans_le hv)
  have hlog := Threshold.log_rootPrefactor_le A.modulus_pos hD hN
  calc
    _ ≤ (100 * Real.log N) ^ (4 * 10 ^ 18 + 13 : ℕ) := actual_gamma_index_mass_with_one_polylog A e hD hN L R t hRN htt
    _ ≤ Threshold.rootPrefactor A.modulus (Real.log N) := gamma_polylog_le_rootPrefactor A hN
    _ = Real.exp (Real.log (Threshold.rootPrefactor A.modulus (Real.log N))) := (Real.exp_log hroot).symm
    _ ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := Real.exp_le_exp.mpr hlog
    _ ≤ _ := Real.exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hv) _) (by norm_num)))

end
end Erdos287.ClassicalDI.Dispersion
