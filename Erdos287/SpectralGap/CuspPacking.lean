module

public import Erdos287.MaassPoincare.SurfaceL2Lift
public import Erdos287.MaassPoincare.FormJet.Basic

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

/-- Genuine cusp packing for any nonnegative invariant density, including the actual Dirichlet
energy density. -/
theorem invariant_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, F z) ≤ ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
      ∫⁻ z in congruenceDomain N, F z := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ≥0∞ := H.indicator F
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : Measurable f := hF.indicator hH
  have hper : ∀ (g : effectiveInfinity N) z, f (g • z) = f z := by
    intro g z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
    have hh : (g • z).im = z.im := by rw [hk, UpperHalfPlane.vadd_im]
    have hvalue : F (g • z) = F z := hinv g.val z
    change (if b ≤ (g • z).im then F (g • z) else 0) = if b ≤ z.im then F z else 0
    rw [hh, hvalue]
  have hpoint (z : UpperHalfPlane) :
      (∑' q : CuspCoset N, f (cuspRepresentative q • z)) ≤
        ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * F z := by
    classical
    let Q := (finite_height_ge hN z hb).toFinset
    have heq : (∑' q : CuspCoset N, f (cuspRepresentative q • z)) = ∑ _q ∈ Q, F z := by
      rw [tsum_eq_sum (s := Q)]
      · apply Finset.sum_congr rfl
        intro q hq
        have hheight : b ≤ (cuspRepresentative q • z).im := by
          rw [PoincareBound.representative_height]
          exact (finite_height_ge hN z hb).mem_toFinset.mp hq
        change H.indicator F (cuspRepresentative q • z) = F z
        rw [Set.indicator_of_mem (show cuspRepresentative q • z ∈ H from hheight), hinv]
      · intro q hq
        apply Set.indicator_of_notMem
        intro hh
        apply hq
        apply (finite_height_ge hN z hb).mem_toFinset.mpr
        change b ≤ height q z
        rwa [← PoincareBound.representative_height]
    have hcard : (Q.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card _ (finite_height_ge hN z hb)] using
        ncard_height_ge_le hN z hb
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hs := PoincareBound.lintegral_periodization f hf hper
  have hleft : (∫⁻ z in standardStrip, f z) = ∫⁻ z in highStrip b, F z := by
    change (∫⁻ z in standardStrip, H.indicator F z) = _
    rw [lintegral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hleft, ← hs]
  exact (lintegral_mono hpoint).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-- The intrinsic Dirichlet energy of a true smooth automorphic function has the same genuine
cusp packing bound as its `L²` mass. -/
theorem energy_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, ENNReal.ofReal (PeriodizationEnergy.energy F.val z)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, ENNReal.ofReal (PeriodizationEnergy.energy F.val z) := by
  apply invariant_lintegral_highStrip_le hN _
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable.ennreal_ofReal _ hb
  intro g z
  exact congrArg (fun c : ℂ => ENNReal.ofReal c.re) (dirichletDensity_smooth_invariant F F g z)

theorem energy_integrable_highStrip {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (PeriodizationEnergy.energy F.val) (highStrip b) := by
  refine ⟨(PeriodizationEnergy.energy_continuous F.property.2.1).measurable.aestronglyMeasurable, ?_⟩
  have hsource : (∫⁻ z in congruenceDomain N,
      ENNReal.ofReal (PeriodizationEnergy.energy F.val z)) < ⊤ := by
    have hi := hE.2
    change (∫⁻ z in congruenceDomain N, ‖PeriodizationEnergy.energy F.val z‖ₑ) < ⊤ at hi
    simpa only [Real.enorm_eq_ofReal (PeriodizationEnergy.energy_nonneg _ _)] using hi
  have hbound := (energy_lintegral_highStrip_le hN F hb).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hsource)
  change (∫⁻ z in highStrip b, ‖PeriodizationEnergy.energy F.val z‖ₑ) < ⊤
  simpa only [Real.enorm_eq_ofReal (PeriodizationEnergy.energy_nonneg _ _)] using hbound

end

end Erdos287.SpectralGap
