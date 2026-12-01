module

public import Erdos287.MaassPoincare.SurfaceL2Lift

/-! The true cusp packing estimate for arbitrary invariant nonnegative densities. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ENNReal

theorem invariant_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (G : UpperHalfPlane → ℝ≥0∞) (hG : Measurable G)
    (hGi : ∀ (g : effectiveGamma0 N) z, G (g • z) = G z) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, G z) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * ∫⁻ z in congruenceDomain N, G z := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let F : UpperHalfPlane → ℝ≥0∞ := H.indicator G
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hF : Measurable F := hG.indicator hH
  have hperiodic : ∀ (g : effectiveInfinity N) z, F (g • z) = F z := by
    intro g z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
    have him : (g • z).im = z.im := by rw [hk, UpperHalfPlane.vadd_im]
    have hgg : G (g • z) = G z := hGi g.val z
    change (if b ≤ (g • z).im then G (g • z) else 0) = if b ≤ z.im then G z else 0
    rw [him, hgg]
  have hpoint (z : UpperHalfPlane) :
      (∑' q : CuspCoset N, F (cuspRepresentative q • z)) ≤
        ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * G z := by
    classical
    let Q := (finite_height_ge hN z hb).toFinset
    have heq : (∑' q : CuspCoset N, F (cuspRepresentative q • z)) = ∑ _q ∈ Q, G z := by
      rw [tsum_eq_sum (s := Q)]
      · apply Finset.sum_congr rfl
        intro q hq
        have hheight : b ≤ (cuspRepresentative q • z).im := by
          rw [representative_height]
          exact (finite_height_ge hN z hb).mem_toFinset.mp hq
        change H.indicator G (cuspRepresentative q • z) = _
        rw [Set.indicator_of_mem (show cuspRepresentative q • z ∈ H from hheight), hGi]
      · intro q hq
        have hheight : ¬ b ≤ (cuspRepresentative q • z).im := by
          rw [representative_height]
          exact fun hh => hq ((finite_height_ge hN z hb).mem_toFinset.mpr hh)
        exact Set.indicator_of_notMem (show cuspRepresentative q • z ∉ H from hheight) _
    have hcard : (Q.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card _ (finite_height_ge hN z hb)] using ncard_height_ge_le hN z hb
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hleft : (∫⁻ z in standardStrip, F z) = ∫⁻ z in highStrip b, G z := by
    change (∫⁻ z in standardStrip, H.indicator G z) = _
    rw [lintegral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hleft, ← lintegral_periodization F hF hperiodic]
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * G z := lintegral_mono hpoint
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Erdos287.PoincareBound
