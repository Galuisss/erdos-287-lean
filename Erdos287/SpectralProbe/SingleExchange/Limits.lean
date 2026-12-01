import Erdos287.SpectralProbe.SingleExchange.Geometry
import Erdos287.SpectralProbe.SingleExchange.UniformBudget
import Erdos287.SpectralProbe.SingleExchange.ResidualBound
import Erdos287.KuznetsovRadial.SameSignOrdinaryBilinearTrace

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem nativeTraceBandPairing_tendsto {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Tendsto (fun j : ℕ => nativeTraceBandPairing g hY N (j : ℝ) I a b hn0) atTop
      (𝓝 (physicalBilinear g (zero_lt_one.trans_le hY) N I a b hn0)) := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  simpa only [nativeTraceBandPairing, positiveBandPairing, physicalBilinear] using
    native_sameSign_ordinary_bilinear_trace N.pos I a b hn hn0 g hY

theorem sourceNativeTrace_tendsto {L Y : ℝ} (hY : 1 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Tendsto (fun j : ℕ => sourceNativeTrace hY L (j : ℝ) I a hn0) atTop
      (𝓝 (sourceGeometry hY L I (fun n => conj (a n)) hn0)) := by
  unfold sourceNativeTrace sourceGeometry
  apply tendsto_finsetSum
  intro l hl
  exact (nativeTraceBandPairing_tendsto (sourceLogTest Y hY) hY l I
    (fun n => conj (a n)) (fun n => conj (a n)) hn hn0).const_mul _

theorem nativeExchangeIntegrand_tendsto {L P Y : ℝ} (hY : 1 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) :
    Tendsto (fun j : ℕ => nativeExchangeIntegrand hY L P (j : ℝ) I a hn0 s) atTop
      (𝓝 (geometryExchangeIntegrand hY L P I (fun n => conj (a n)) hn0 s)) := by
  unfold nativeExchangeIntegrand geometryExchangeIntegrand
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro c hc
  exact (nativeTraceBandPairing_tendsto ((sourceLogTest Y hY).mellinTwist s) hY c I _ _ hn hn0).const_mul _

theorem traceResidual_tendsto_zero {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnPlo : ∀ n ∈ I, P ≤ (n : ℝ)) (hnPhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T → RadialGap N.pos T I (fun n hnI => (hn n hnI).ne')) :
    Tendsto (fun j : ℕ => traceResidual hY L P (j : ℝ) I a (fun n hnI => (hn n hnI).ne')) atTop (𝓝 0) := by
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  have hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P := by
    intro n hnI
    rw [Nat.cast_natAbs, abs_of_pos (hn n hnI)]
    exact hnPhi n hnI
  have hj : ∀ᶠ j : ℕ in atTop, 1 / 4 ≤ (j : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hh : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hpoint (s : ℝ) : Tendsto (fun j : ℕ => correctedExchangeIntegrand hY L P (j : ℝ) I a hn0 s)
      atTop (𝓝 (geometryExchangeIntegrand hY L P I (fun n => conj (a n)) hn0 s)) := by
    apply (nativeExchangeIntegrand_tendsto hY I a hn hn0 s).congr'
    filter_upwards [hj] with j hj
    exact nativeExchangeIntegrand_eq_corrected hY L P (j : ℝ) hj I a hn0
      (fun c hc => hgap c (j : ℝ) hj) s
  have hint : Tendsto (fun j : ℕ => ∫ s : ℝ, correctedExchangeIntegrand hY L P (j : ℝ) I a hn0 s)
      atTop (𝓝 (∫ s : ℝ, geometryExchangeIntegrand hY L P I (fun n => conj (a n)) hn0 s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (mellinMajorant L P Y U I a hn0)
    · filter_upwards [hj] with j hj
      exact (correctedExchangeIntegrand_integrable hL hP hY (j : ℝ) hj I a hn hnP).aestronglyMeasurable
    · filter_upwards [hj] with j hj
      exact Eventually.of_forall (norm_correctedExchangeIntegrand_le hL hP hY hj hU I a hn hnP)
    · exact mellinMajorant_integrable L P Y U I a hn0
    · exact Eventually.of_forall hpoint
  have hs := sourceNativeTrace_tendsto (L := L) hY I a hn hn0
  rw [sourceGeometry_eq_mellin hL hP hY I (fun n => conj (a n)) hn hnPlo hnPhi] at hs
  simpa only [traceResidual, sub_self] using hs.sub hint

end
end Erdos287.SpectralProbe.SingleExchange
