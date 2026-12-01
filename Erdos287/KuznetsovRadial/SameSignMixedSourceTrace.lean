import Erdos287.KuznetsovRadial.SameSignMixedCutoffTrace
import Erdos287.KuznetsovRadial.SameSignSourceMixedTwoLimits
import Erdos287.KuznetsovRadial.SameSignSourceRadialCutoff

/-! Complete actual mixed-cusp source traces after the Watson cutoff and spectral band limits. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Every genuine expanding compact inverse source has its full same-sign mixed-cusp trace. -/
theorem nativeDI_mixed_sameSign_source_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {Y R : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_gt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ)))
          (cutoffVolterraSource g hY R))
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_gt hm)
        (Real.exp_pos (-2 * R)) (sameSignVolterraTransform (cutoffVolterraSource g hY R)))) := by
  let hu0 : 0 < u := by omega
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlU : Real.exp (-2 * R) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
  have hφ := cutoffVolterraSource_contDiff g hY hR0
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  exact sameSignSource_mixed_singleton_di_tendsto_of_cutoff_trace w hu0 hv n m
    (ne_of_gt hn) (ne_of_gt hm) g hY hR
    (mixedSameSignCutoffGeometricSum hu0 hv (ne_of_gt hn) (ne_of_gt hm)
      (Real.exp_pos (-2 * R)) (cutoffVolterraSource g hY R))
    (mixedPhysicalGeometricSum hu0 hv (ne_of_gt hn) (ne_of_gt hm)
      (Real.exp_pos (-2 * R)) (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    (fun D hD => nativeDI_mixed_sameSign_cutoff_trace w hu hv hn hm hφ
      (Real.exp_pos (-2 * R)) hlU (zero_lt_one.trans_le hD) hcut)
    (mixedSameSignCutoffGeometricSum_tendsto hu0 hv (ne_of_gt hn) (ne_of_gt hm)
      hφ (Real.exp_pos (-2 * R)) hcut)

end

end Erdos287.KuznetsovRadial
