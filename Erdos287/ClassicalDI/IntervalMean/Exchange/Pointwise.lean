import Erdos287.ClassicalDI.IntervalMean.Exchange.Exceptional
import Erdos287.ClassicalDI.IntervalMean.Exchange.Source

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def nativeExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c∈sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    nativeTraceBandPairing ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist (fun _=>1) (-s/2)) (spectralTwist (fun _=>1) (s/2)) hn0

theorem nativeExchangeIntegrand_tendsto {Y : ℝ} (hY : 1 ≤ Y) (L P : ℝ)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (s : ℝ) :
    Tendsto (fun j : ℕ => nativeExchangeIntegrand hY L P j I (fun n hnI => (hn n hnI).ne') s)
      atTop (𝓝 (geometryExchangeIntegrand hY L P I (fun _=>1) (fun n hnI => (hn n hnI).ne') s)) := by
  unfold nativeExchangeIntegrand geometryExchangeIntegrand
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro c hc
  exact (nativeTraceBandPairing_tendsto ((Tests.logTest Y hY).mellinTwist s) hY c I
    (spectralTwist (fun _=>1) (-s/2)) (spectralTwist (fun _=>1) (s/2)) hn _).const_mul _

theorem nativeExchangeIntegrand_partition {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (hU : 1/4 ≤ U)
    (I : Finset ℤ) (hn0 : ∀ n∈I,n≠0) (s : ℝ) :
    nativeExchangeIntegrand hY L P U I hn0 s =
      -Ordinary.exchangeSpectralIntegrand hY L P U I (fun _=>1) hn0 s -
        exceptionalExchangeIntegrand hY L P U I hn0 s := by
  classical
  unfold nativeExchangeIntegrand Ordinary.exchangeSpectralIntegrand exceptionalExchangeIntegrand
  simp only [nativeTraceBandPairing_partition _ hY _ U hU,ExchangeBudget.Signed.spectralError,
    Ordinary.spectralError,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,mul_neg,Finset.sum_neg_distrib]

/-- The second native trace is taken at each Mellin frequency before integrating. -/
theorem norm_geometryExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n)
    (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) (s : ℝ) :
    ‖geometryExchangeIntegrand hY L P I (fun _=>1) (fun n hnI => (hn n hnI).ne') s‖ ≤
      (10000000000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(P*Y/L+P)*
        ExchangeBudget.coefficientMass I (fun _=>1))*((1+|s|)^6*‖Tests.levelFourierDensity s‖)+
      (36*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*
        exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY))*
          ((1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
  apply le_of_tendsto (nativeExchangeIntegrand_tendsto hY L P I hn s).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
  rw [nativeExchangeIntegrand_partition hY L P j (by linarith) I _ s]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add (Ordinary.norm_exchangeSpectralIntegrand_le hL hP hY j I (fun _=>1) hn hnP s)
    (norm_exceptionalExchangeIntegrand_le hL hP hY j (by linarith) hI hIP _ s)

end
end Erdos287.ClassicalDI.IntervalMean
