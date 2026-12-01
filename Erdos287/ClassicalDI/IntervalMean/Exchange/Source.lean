import Erdos287.ClassicalDI.IntervalMean.NativeSource
import Erdos287.ClassicalDI.IntervalMean.Ordinary

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma sourceNativeTrace_one_tendsto {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (hn0 : ∀ n∈I,n≠0) :
    Tendsto (fun j : ℕ => sourceNativeTrace hY L (j : ℝ) I (fun _=>1) hn0) atTop
      (𝓝 (sourceGeometry hY L I (fun _=>1) hn0)) := by
  unfold sourceNativeTrace sourceGeometry
  apply tendsto_finset_sum
  intro l hl
  simpa only [map_one] using
    (nativeTraceBandPairing_tendsto (Tests.logTest Y hY) hY l I (fun _=>1) (fun _=>1) hn hn0).const_mul
      (Tests.levelWeight (Real.log ((l : ℝ)/L)))

lemma sourceSpectralError_one_eq {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ)
    (I : Finset ℤ) (hn0 : ∀ n∈I,n≠0) :
    sourceSpectralError hY L U I (fun _=>1) hn0 =
      Ordinary.sourceSpectralError hY L U I (fun _=>1) hn0 := by
  simp only [sourceSpectralError,Ordinary.sourceSpectralError,ExchangeBudget.Signed.spectralError,
    Ordinary.spectralError,map_one]

/-- The first actual native trace turns interval energy into its genuine Kloosterman geometry. -/
theorem mean_le_source_geometry {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) :
    mean L Y I (fun _=>1) (fun n hnI => (hn n hnI).ne') ≤
      16*(1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*coefficientMass I (fun _=>1)+
        ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖) := by
  let hn0 : ∀ n∈I,n≠0 := fun n hnI => (hn n hnI).ne'
  let B := 1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*coefficientMass I (fun _=>1)
  let G := sourceGeometry hY L I (fun _=>1) hn0
  have ht := sourceNativeTrace_one_tendsto hY L I hn hn0
  have hlim : Tendsto (fun j : ℕ => 16*(B+(sourceNativeTrace hY L (j : ℝ) I (fun _=>1) hn0).re))
      atTop (𝓝 (16*(B+G.re))) :=
    (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp ht)).const_mul 16
  have hm : mean L Y I (fun _=>1) hn0 ≤ 16*(B+G.re) := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
    have henv := sourceEnvelope_le_nativeTrace (L:=L) hY (j : ℝ) (by linarith) I (fun _=>1) hn0
    have hmean := mean_le_sourceEnvelope hL hY I (fun _=>1) hn0
    have herror := Ordinary.norm_sourceSpectralError_le hL hP hY (j : ℝ) I (fun _=>1) hn hnP
    rw [← sourceSpectralError_one_eq] at herror
    have hre := (Complex.re_le_norm (sourceSpectralError hY L (j : ℝ) I (fun _=>1) hn0)).trans herror
    dsimp only [B] at *
    linarith
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Complex.re_le_norm G) B) (by norm_num))

end
end Erdos287.ClassicalDI.IntervalMean
