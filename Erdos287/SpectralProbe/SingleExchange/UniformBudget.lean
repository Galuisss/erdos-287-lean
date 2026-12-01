import Erdos287.SpectralProbe.SingleExchange.TraceMellin

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def spectralBudgetAt {Y : ℝ} (hY : 1 ≤ Y) (L P T : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ‖Signed.sourceSpectralError hY L T I (fun n => conj (a n)) hn0‖ +
    (∫ s : ℝ, ‖Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0 s‖) +
    ‖sourceQuarterPairing hY L T I a hn0‖ +
    (∫ s : ℝ, ‖quarterExchangeIntegrand hY L P T I (fun n => conj (a n)) hn0 s‖) +
    (∫ s : ℝ, ‖reversedExceptionalExchangeIntegrand hY L P T I a hn0 s‖)

lemma quarter_combined_budget {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (T : ℝ) (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖sourceQuarterPairing hY L T I a hn0‖ +
      (∫ s : ℝ, ‖quarterExchangeIntegrand hY L P T I (fun n => conj (a n)) hn0 s‖) ≤
        Real.exp 500000 * (1 + Real.log (2 * Y)) * (L + P + P * Y / L) * coefficientMass I a := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hC : 0 < P * Y / L := div_pos (mul_pos hP hY0) hL
  have hA := coefficientMass_nonneg I a
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have ho := norm_sourceQuarterPairing_le hL hP hY T hT I a hn0 hnP
  have he := integral_norm_quarterExchangeIntegrand_le hL hP hY T hT I (fun n => conj (a n)) hn0 hnP
  rw [coefficientMass_conj] at he
  have hLp : L + P ≤ L + P + P * Y / L := by linarith
  have hCp : P * Y / L + P ≤ L + P + P * Y / L := by linarith
  have hn : (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 52 := by norm_num
  calc
    _ ≤ (10 : ℝ) ^ 15 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P) * coefficientMass I a +
      (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (P * Y / L + P) * coefficientMass I a := add_le_add ho he
    _ ≤ (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P + P * Y / L) * coefficientMass I a +
      (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P + P * Y / L) * coefficientMass I a := by gcongr
    _ = ((2 * (10 : ℝ) ^ 52) * Real.exp 301200) * (1 + Real.log (2 * Y)) *
        (L + P + P * Y / L) * coefficientMass I a := by ring
    _ ≤ _ := by gcongr; exact numerical_exchange_coefficient

lemma numerical_once_coefficient : (32 : ℝ) * Real.exp 500000 ≤ Real.exp 1000000 := by
  have hh : (32 : ℝ) ≤ Real.exp 500000 := by linarith [Real.add_one_le_exp (500000 : ℝ)]
  calc
    _ ≤ Real.exp 500000 * Real.exp 500000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

theorem spectralBudgetAt_bound {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {T U : ℝ} (hT : 1 / 4 ≤ T) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    16 * spectralBudgetAt hY L P T I a (fun n hnI => (hn n hnI).ne') ≤
      Real.exp 1000000 * (1 + Real.log (2 * Y)) *
        ((L + P + P * Y / L) * coefficientMass I a + exceptionalDyadicTwistSup (P * Y / L) U Y I a (fun n hnI => (hn n hnI).ne')) := by
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  let X := (L + P + P * Y / L) * coefficientMass I a
  let S := exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0
  let K := Real.exp 500000 * (1 + Real.log (2 * Y))
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hC : 0 < P * Y / L := div_pos (mul_pos hP hY0) hL
  have hA := coefficientMass_nonneg I a
  have hS : 0 ≤ S := exceptionalDyadicTwistSup_nonneg hC hP hY0 U hU I a hn0 hnP
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs := Signed.source_and_exchange_spectral_budget hL hP hY T I (fun n => conj (a n)) hn hnP
  rw [coefficientMass_conj] at hs
  have hq := quarter_combined_budget hL hP hY T hT I a hn0 hnP
  have he := integral_norm_reversedExceptionalExchangeIntegrand_le hL hP hY T hT I a hn0 hnP
  rw [exceptionalDyadicTwistSup_band_independent (P * Y / L) hT hU Y I a hn0] at he
  have hb : spectralBudgetAt hY L P T I a hn0 ≤ K * X + K * X + K * S := by
    unfold spectralBudgetAt
    dsimp only [K, X, S]
    nlinarith
  calc
    _ ≤ 16 * (K * X + K * X + K * S) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ (32 * Real.exp 500000) * (1 + Real.log (2 * Y)) * (X + S) := by
      dsimp [K]
      nlinarith [mul_nonneg hK hS]
    _ ≤ _ := by
      change _ ≤ Real.exp 1000000 * (1 + Real.log (2 * Y)) * (X + S)
      gcongr
      exact numerical_once_coefficient

end
end Erdos287.SpectralProbe.SingleExchange
