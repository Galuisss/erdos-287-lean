import Erdos287.KuznetsovRadial.SameSignOrdinarySourceTrace
import Erdos287.KuznetsovRadial.SameSignOrdinaryNeumannSplit
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier

/-! The complete actual same-sign Kuznetsov trace at the ordinary cusp, with its diagonal paid. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def sameSignOrdinaryMaassBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun t => sameSignPositiveMultiplier g (t : ℝ))
    (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))

lemma sameSignOrdinarySourceMatrix_eq_neg {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (fun t => 2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder (t : ℝ)))
      (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
      (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')) =
      -sameSignOrdinaryMaassBandPairing hN U g n m hn hm := by
  have he := sameSignSource_matrix_eq_negativeDI (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) g hY
    (bandRadialCoefficient hN U (m : ℤ) (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U (n : ℤ) (by exact_mod_cast hn.ne'))
    (bandRadialCoefficient_scalar_positive hN U _ _) (bandRadialCoefficient_scalar_positive hN U _ _)
  exact he.trans (spectrumMatrixSpectralIntegral_neg (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) (fun t => sameSignPositiveMultiplier g (t : ℝ)) _ _)

/-- The complete native ordinary same-sign trace, including all even holomorphic weights. -/
theorem native_sameSign_ordinary_trace {N : ℕ} [NeZero N] (hN : 0 < N)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => neumannHolomorphicSpectrum g N n m -
      sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n m hn hm) atTop
      (𝓝 (ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  have ht := (native_sameSign_ordinary_source_matrix_trace hN hn hm g (zero_lt_one.trans_le hY)).const_add
    (neumannHolomorphicSpectrum g N n m)
  simp_rw [sameSignOrdinarySourceMatrix_eq_neg hN _ g hY n m hn hm] at ht
  rw [ordinary_neumann_complement_geometry_eq g (zero_lt_one.trans_le hY) hn hm] at ht
  have hc (a b : ℂ) : a + (b - a) = b := by ring
  rw [hc] at ht
  simpa only [sub_eq_add_neg] using ht

end

end Erdos287.KuznetsovRadial
