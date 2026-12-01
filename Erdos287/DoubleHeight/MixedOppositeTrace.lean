import Erdos287.DoubleHeight.MixedCutoffTrace
import Erdos287.KuznetsovRadial.MixedSingletonLimits
import Erdos287.KuznetsovRadial.PhysicalSmooth
import Erdos287.KuznetsovRadial.DIOppositeInverse

/-! The complete actual mixed-cusp opposite-sign DI trace for source logarithmic tests. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem nativeDI_mixed_opposite_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) g.physical)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_lt hm)
        (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let hu0 : 0 < u := by omega
  let l := Real.exp (-10) / Y
  let U := Real.exp 10 / Y
  have hl : 0 < l := div_pos (Real.exp_pos _) hY
  have hlU : l ≤ U := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hY.le
  have hcut : ∀ P, g.physical P ≠ 0 → l ≤ P ∧ P ≤ U := by
    intro P hP
    exact ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  have hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z := by
    intro z hz
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window_on_tsupport hz).1)
  exact mixed_singleton_di_tendsto_of_cutoff_trace w hu0 hv n m (ne_of_gt hn) (ne_of_lt hm)
    g hY hl hlower
    (mixedCutoffGeometricSum hu0 hv (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (mixedPhysicalGeometricSum hu0 hv (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (fun D hD => nativeDI_mixed_cutoff_trace w hu hv hn hm (logTest_physical_contDiff g hY)
      hl hlU (lt_of_lt_of_le zero_lt_one hD) hcut)
    (mixedCutoffGeometricSum_tendsto hu0 hv (ne_of_gt hn) (ne_of_lt hm)
      (logTest_physical_continuous g hY) hl hcut)

theorem native_opposite_mixed_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (oppositeRegularProfile (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((2 / Real.pi : ℝ) • mixedPhysicalGeometricSum (by omega : 0 < u) hv
        (ne_of_gt hn) (ne_of_lt hm) (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let hu0 : 0 < u := by omega
  have ht := (nativeDI_mixed_opposite_trace w hu hv hn hm g hY).const_smul (2 / Real.pi : ℝ)
  have he (j : ℕ) : (2 / Real.pi : ℝ) • inner ℂ
      (CuspTransport.unitary w hu0
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) g.physical)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n (ne_of_gt hn))) =
      inner ℂ (CuspTransport.unitary w hu0
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (oppositeRegularProfile (Nat.mul_pos hu0 hv) (j : ℝ) g)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n (ne_of_gt hn))) := by
    rw [complexCFC_diTestProfile_eq_opposite _ _ g hY, ContinuousLinearMap.smul_apply]
    change (2 / Real.pi : ℝ) • ((innerSL ℂ (CuspTransport.unitary w hu0
      (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m (ne_of_lt hm))))
      ((Real.pi / 2 : ℝ) • _)) = _
    have hc : (2 / Real.pi : ℝ) * (Real.pi / 2) = 1 := by field_simp
    rw [(innerSL ℂ _).map_smul_of_tower, smul_smul, hc, one_smul]
    rfl
  simpa only [he] using ht

end
end Erdos287.DoubleHeight
