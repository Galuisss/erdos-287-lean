import Erdos287.SpectralProbe.SingleExchange.QuarterBudget
import Erdos287.SpectralProbe.SingleExchange.ExceptionalReversed
import Erdos287.SpectralProbe.BandMassCompatibility

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma conj_twist_conj (a : ℤ → ℂ) (t : ℝ) :
    (fun n => conj (spectralTwist (fun m => conj (a m)) t n)) = spectralTwist a (-t) := by
  funext n
  unfold spectralTwist
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_neg]
  congr 2
  ring

def correctedExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  -Signed.exchangeSpectralIntegrand hY L P U I (fun n => conj (a n)) hn0 s -
    reversedExceptionalExchangeIntegrand hY L P U I a hn0 s +
      quarterExchangeIntegrand hY L P U I (fun n => conj (a n)) hn0 s

def nativeExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    nativeTraceBandPairing ((sourceLogTest Y hY).mellinTwist s) hY c U I
      (spectralTwist (fun n => conj (a n)) (-s / 2))
      (spectralTwist (fun n => conj (a n)) (s / 2)) hn0

theorem nativeExchangeIntegrand_eq_corrected {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ)
    (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hgap : ∀ c ∈ sourceExchangeLevels L P Y, RadialGap c.pos U I hn0) (s : ℝ) :
    nativeExchangeIntegrand hY L P U I a hn0 s = correctedExchangeIntegrand hY L P U I a hn0 s := by
  classical
  unfold nativeExchangeIntegrand correctedExchangeIntegrand Signed.exchangeSpectralIntegrand
    reversedExceptionalExchangeIntegrand quarterExchangeIntegrand
  rw [Finset.mul_sum]
  calc
    _ = ∑ c ∈ sourceExchangeLevels L P Y,
        (-(levelFourierDensity s * levelMellinPhase Y L c s *
          Signed.spectralError ((sourceLogTest Y hY).mellinTwist s) hY c U I
            (spectralTwist (fun n => conj (a n)) (-s / 2)) (spectralTwist (fun n => conj (a n)) (s / 2)) hn0) -
        (levelFourierDensity s * levelMellinPhase Y L c s *
          exceptionalPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
            (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0) +
        (levelFourierDensity s * levelMellinPhase Y L c s *
          quarterBilinearPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
            (fun n => conj (spectralTwist (fun n => conj (a n)) (-s / 2) n))
            (fun n => conj (spectralTwist (fun n => conj (a n)) (s / 2) n)) hn0)) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [nativeTraceBandPairing_partition ((sourceLogTest Y hY).mellinTwist s) hY c U hU I
        _ _ hn0 (hgap c hc)]
      simp_rw [conj_twist_conj]
      simp only [neg_div, neg_neg]
      ring
    _ = _ := by
      simp only [Finset.mul_sum, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring

theorem correctedExchangeIntegrand_integrable {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Integrable (correctedExchangeIntegrand hY L P U I a (fun n hnI => (hn n hnI).ne')) := by
  exact ((Signed.exchangeSpectralIntegrand_integrable hL hP hY U I (fun n => conj (a n)) hn hnP).neg.sub
    (reversedExceptionalExchangeIntegrand_integrable hL hP hY U hU I a _ hnP)).add
    (quarterExchangeIntegrand_integrable hL hP hY U hU I (fun n => conj (a n)) _ hnP)

def mellinMajorant (L P Y U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℝ :=
  (((2 * (10 : ℝ) ^ 22) * Real.exp 301200 * (1 + Real.log (2 * Y)) *
      (P * Y / L + P) * coefficientMass I a) +
    (10 : ℝ) ^ 18 * Real.exp 200 * (1 + Real.log (2 * Y)) * exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0) *
      ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖)

theorem mellinMajorant_integrable (L P Y U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Integrable (mellinMajorant L P Y U I a hn0) :=
  levelFourierDensity_sixth_integrable.const_mul _

theorem norm_correctedExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {T U : ℝ} (hT : 1 / 4 ≤ T) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (s : ℝ) :
    ‖correctedExchangeIntegrand hY L P T I a (fun n hnI => (hn n hnI).ne') s‖ ≤
      mellinMajorant L P Y U I a (fun n hnI => (hn n hnI).ne') s := by
  have hs := Signed.norm_exchangeSpectralIntegrand_le hL hP hY T I (fun n => conj (a n)) hn hnP s
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  have he := norm_reversedExceptionalExchangeIntegrand_le hL hP hY T hT I a hn0 hnP s
  have hq := norm_quarterExchangeIntegrand_le hL hP hY T hT I (fun n => conj (a n)) hn0 hnP s
  rw [coefficientMass_conj] at hs hq
  rw [exceptionalDyadicTwistSup_band_independent (P * Y / L) hT hU Y I a hn0] at he
  have htr := norm_add_le
    (-Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0 s -
      reversedExceptionalExchangeIntegrand hY L P T I a hn0 s)
    (quarterExchangeIntegrand hY L P T I (fun n => conj (a n)) hn0 s)
  have hsub := norm_sub_le
    (-Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0 s)
    (reversedExceptionalExchangeIntegrand hY L P T I a hn0 s)
  rw [norm_neg] at hsub
  change ‖correctedExchangeIntegrand hY L P T I a _ s‖ ≤ _ at htr
  unfold mellinMajorant
  nlinarith

end
end Erdos287.SpectralProbe.SingleExchange
