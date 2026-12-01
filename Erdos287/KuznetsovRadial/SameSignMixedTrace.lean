import Erdos287.KuznetsovRadial.SameSignMixedMatrixTrace
import Erdos287.KuznetsovRadial.SameSignMixedNeumannSplit
import Erdos287.KuznetsovRadial.SameSignMixedMaassBand

/-! The complete native same-sign Kuznetsov trace at the actual normalized mixed cusp pair. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare
  SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Full same-sign mixed-cusp Kuznetsov: the actual complete native holomorphic spectrum
minus the actual positive Maass/surface-PVM integral equals the physical Kloosterman trace. -/
theorem native_sameSign_mixed_trace {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => mixedNeumannHolomorphicSpectrum w (by omega : 0 < u) g n m -
      sameSignMixedMaassBandPairing w (by omega : 0 < u) hv (j : ℝ) g n m hn hm) atTop
      (𝓝 (mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (by omega : 0 < u) hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  let hu0 : 0 < u := by omega
  have ht := (native_sameSign_mixed_source_matrix_trace w hu hv hn hm g
    (zero_lt_one.trans_le hY)).const_add (mixedNeumannHolomorphicSpectrum w hu0 g n m)
  simp_rw [sameSignMixedSourceMatrix_eq_neg w hu0 hv _ g hY n m hn hm] at ht
  rw [mixed_neumann_complement_geometry_eq w hu hv g (zero_lt_one.trans_le hY) hn hm] at ht
  have hc (a b : ℂ) : a + (b - a) = b := by ring
  rw [hc] at ht
  simpa only [sub_eq_add_neg] using ht

end

end Erdos287.KuznetsovRadial
