import Erdos287.SpectralProbe.SingleExchange.QuarterPairing
import Erdos287.SpectralProbe.SingleExchange.Coercivity
import Erdos287.SpectralProbe.SingleExchange.Aggregate

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma norm_sourceQuarterPairing_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖sourceQuarterPairing hY L U I a hn0‖ ≤ (10 : ℝ) ^ 15 * Real.exp 301200 *
      (1 + Real.log (2 * Y)) * (L + P) * coefficientMass I a := by
  let B := Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 * coefficientMass I a
  have hA := coefficientMass_nonneg I a
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (l : ℕ+) : ‖quarterSameSignPairing (sourceLogTest Y hY) hY l.pos U I a hn0‖ ≤
      B * (1 + P / (l : ℝ)) := by
    have hh := quarterSameSignPairing_bound (sourceLogTest Y hY) hY l.pos U hU I a hP hn0 hnP
    have hD := sourceLogTest_derivativeBudget Y hY
    have hl0 : (0 : ℝ) < l := by exact_mod_cast l.pos
    apply hh.trans
    change _ ≤ B * (1 + P / (l : ℕ))
    dsimp [B]
    calc
      _ ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
          (1 + P / (l : ℕ)) * coefficientMass I a := by
        change _ ≤ _ * ∑ n ∈ I, ‖a n‖ ^ 2
        gcongr
      _ = _ := by ring
  have hh := weighted_source_norm_le hL hP.le hB _ hp
  change ‖sourceQuarterPairing hY L U I a hn0‖ ≤ B * (27 * (L + P)) at hh
  apply hh.trans
  have hbase : 0 ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P) * coefficientMass I a := by positivity
  dsimp [B]
  nlinarith

def quarterExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    quarterBilinearPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
      (fun n => conj (spectralTwist a (-s / 2) n)) (fun n => conj (spectralTwist a (s / 2) n)) hn0

lemma stronglyMeasurable_quarterExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    StronglyMeasurable (quarterExchangeIntegrand hY L P U I a hn0) := by
  classical
  have ha : ∀ n ∈ I, Continuous (fun s : ℝ => conj (spectralTwist a (-s / 2) n)) := by
    intro n _
    unfold spectralTwist
    fun_prop
  have hb : ∀ n ∈ I, Continuous (fun s : ℝ => conj (spectralTwist a (s / 2) n)) := by
    intro n _
    unfold spectralTwist
    fun_prop
  unfold quarterExchangeIntegrand
  apply levelFourierDensity_continuous.stronglyMeasurable.mul
  apply Finset.stronglyMeasurable_fun_sum
  intro c hc
  have hp : Continuous (fun s : ℝ => levelMellinPhase Y L c s) := by unfold levelMellinPhase; fun_prop
  exact hp.stronglyMeasurable.mul (stronglyMeasurable_quarterBilinearPairing_mellinTwist
    (sourceLogTest Y hY) hY c.pos U I _ _ hn0 ha hb)

lemma norm_quarterExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (s : ℝ) :
    ‖quarterExchangeIntegrand hY L P U I a hn0 s‖ ≤
      ((10 : ℝ) ^ 22 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (P * Y / L + P) * coefficientMass I a) *
        ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by
  let B := Real.exp 301200 * (1 + Real.log (2 * Y)) *
    10000000000000000 * (1 + |s|) ^ 6 * coefficientMass I a
  have hA := coefficientMass_nonneg I a
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm (t : ℝ) : coefficientMass I (fun n => conj (spectralTwist a t n)) = coefficientMass I a :=
    (coefficientMass_conj I _).trans (coefficientMass_twist I a t)
  have hp (c : ℕ+) : ‖quarterBilinearPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
      (fun n => conj (spectralTwist a (-s / 2) n)) (fun n => conj (spectralTwist a (s / 2) n)) hn0‖ ≤
        B * (1 + P / (c : ℝ)) := by
    have hh := norm_quarterBilinearPairing_le ((sourceLogTest Y hY).mellinTwist s) hY c.pos U hU I
      (fun n => conj (spectralTwist a (-s / 2) n)) (fun n => conj (spectralTwist a (s / 2) n))
      hP hn0 hnP hA (hm (-s / 2)) (hm (s / 2))
    have hD := sourceLogTest_twist_budget Y hY s
    have hc0 : (0 : ℝ) < c := by exact_mod_cast c.pos
    apply hh.trans
    change _ ≤ B * (1 + P / (c : ℕ))
    dsimp [B]
    calc
      _ ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) * (10000000000000000 * (1 + |s|) ^ 6) *
          (1 + P / (c : ℕ)) * coefficientMass I a := by gcongr
      _ = _ := by ring
  have hh := weighted_exchange_norm_le hL hP hY0 hB s _ hp
  change ‖quarterExchangeIntegrand hY L P U I a hn0 s‖ ≤ _ at hh
  apply hh.trans
  have hbase : 0 ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) * (P * Y / L + P) * coefficientMass I a *
      ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by positivity
  dsimp [B]
  nlinarith

theorem quarterExchangeIntegrand_integrable {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Integrable (quarterExchangeIntegrand hY L P U I a hn0) := by
  apply (levelFourierDensity_sixth_integrable.const_mul
    ((10 : ℝ) ^ 22 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
      (P * Y / L + P) * coefficientMass I a)).mono'
    (stronglyMeasurable_quarterExchangeIntegrand hY L P U I a hn0).aestronglyMeasurable
  exact Eventually.of_forall (norm_quarterExchangeIntegrand_le hL hP hY U hU I a hn0 hnP)

theorem integral_norm_quarterExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ s : ℝ, ‖quarterExchangeIntegrand hY L P U I a hn0 s‖) ≤
      (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (P * Y / L + P) * coefficientMass I a := by
  let B := (10 : ℝ) ^ 22 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (P * Y / L + P) * coefficientMass I a
  have hA := coefficientMass_nonneg I a
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∫ s : ℝ, B * ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖) :=
      integral_mono (quarterExchangeIntegrand_integrable hL hP hY U hU I a hn0 hnP).norm
        (levelFourierDensity_sixth_integrable.const_mul B) (norm_quarterExchangeIntegrand_le hL hP hY U hU I a hn0 hnP)
    _ = B * ∫ s : ℝ, (1 + |s|) ^ 6 * ‖levelFourierDensity s‖ := integral_const_mul _ _
    _ ≤ B * 1000000000000000000000000000000 := mul_le_mul_of_nonneg_left levelFourierDensity_sixth_moment_le hB
    _ = _ := by dsimp [B]; ring

end
end Erdos287.SpectralProbe.SingleExchange
