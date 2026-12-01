import Erdos287.SpectralProbe.SingleExchange.UniformBudget

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def traceResidual {Y : ℝ} (hY : 1 ≤ Y) (L P T : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  sourceNativeTrace hY L T I a hn0 - ∫ s : ℝ, correctedExchangeIntegrand hY L P T I a hn0 s

theorem exceptionalMean_le_budget_residual {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {T U : ℝ} (hT : 1 / 4 ≤ T) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ l ∈ positiveLevelRange ⌊9 * L⌋₊, RadialGap l.pos T I (fun n hnI => (hn n hnI).ne')) :
    exceptionalRealMean L U Y I a (fun n hnI => (hn n hnI).ne') ≤
      16 * (spectralBudgetAt hY L P T I a (fun n hnI => (hn n hnI).ne') +
        (traceResidual hY L P T I a (fun n hnI => (hn n hnI).ne')).re) := by
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  have hs := Signed.exchangeSpectralIntegrand_integrable hL hP hY T I (fun n => conj (a n)) hn hnP
  have he := reversedExceptionalExchangeIntegrand_integrable hL hP hY T hT I a hn0 hnP
  have hq := quarterExchangeIntegrand_integrable hL hP hY T hT I (fun n => conj (a n)) hn0 hnP
  let is : ℂ := ∫ s : ℝ, Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0 s
  let ie : ℂ := ∫ s : ℝ, reversedExceptionalExchangeIntegrand hY L P T I a hn0 s
  let iq : ℂ := ∫ s : ℝ, quarterExchangeIntegrand hY L P T I (fun n => conj (a n)) hn0 s
  have hc : (∫ s : ℝ, correctedExchangeIntegrand hY L P T I a hn0 s) = -is - ie + iq := by
    calc
      _ = (∫ s : ℝ, -Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0 s -
          reversedExceptionalExchangeIntegrand hY L P T I a hn0 s) + iq := integral_add (hs.neg.sub he) hq
      _ = _ := by
        simpa only [Pi.neg_apply, integral_neg, is, ie] using
          congrArg (fun z : ℂ => z + iq) (integral_sub hs.neg he)
  have hnorm : ‖∫ s : ℝ, correctedExchangeIntegrand hY L P T I a hn0 s‖ ≤
      (∫ s : ℝ, ‖Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0 s‖) +
      (∫ s : ℝ, ‖reversedExceptionalExchangeIntegrand hY L P T I a hn0 s‖) +
      (∫ s : ℝ, ‖quarterExchangeIntegrand hY L P T I (fun n => conj (a n)) hn0 s‖) := by
    rw [hc]
    have h₁ := norm_add_le (-is - ie) iq
    have h₂ := norm_sub_le (-is) ie
    rw [norm_neg] at h₂
    have h₃ := norm_integral_le_integral_norm (μ := volume) (Signed.exchangeSpectralIntegrand hY L P T I (fun n => conj (a n)) hn0)
    have h₄ := norm_integral_le_integral_norm (μ := volume) (reversedExceptionalExchangeIntegrand hY L P T I a hn0)
    have h₅ := norm_integral_le_integral_norm (μ := volume) (quarterExchangeIntegrand hY L P T I (fun n => conj (a n)) hn0)
    change ‖is‖ ≤ _ at h₃
    change ‖ie‖ ≤ _ at h₄
    change ‖iq‖ ≤ _ at h₅
    linarith
  have hmean := (exceptionalRealMean_le_sourceEnvelope hL hY T I a hn0).trans
    (sourceEnvelope_le_nativeTrace (L := L) hY T hT I a hn0 hgap)
  rw [← exceptionalRealMean_band_independent L hU hT Y I a hn0] at hmean
  have hsr := Complex.re_le_norm (Signed.sourceSpectralError hY L T I (fun n => conj (a n)) hn0)
  have hqr := Complex.re_le_norm (-sourceQuarterPairing hY L T I a hn0)
  simp only [Complex.neg_re, norm_neg] at hqr
  have htr := Complex.re_le_norm (∫ s : ℝ, correctedExchangeIntegrand hY L P T I a hn0 s)
  have hres : (sourceNativeTrace hY L T I a hn0).re = (traceResidual hY L P T I a hn0).re +
      (∫ s : ℝ, correctedExchangeIntegrand hY L P T I a hn0 s).re := by
    unfold traceResidual
    simp only [Complex.sub_re]
    ring
  unfold spectralBudgetAt
  linarith

end
end Erdos287.SpectralProbe.SingleExchange
