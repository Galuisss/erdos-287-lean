module

public import Erdos287.SpectralGap.CuspPacking

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

/-- The actual finite cusp integral of a nonnegative invariant surface density. -/
theorem invariant_integrable_highStrip_and_integral_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hinv : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn F (highStrip b) ∧
      (∫ z in highStrip b, F z) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in congruenceDomain N, F z := by
  have hsource : (∫⁻ z in congruenceDomain N, ENNReal.ofReal (F z)) < ⊤ := by
    have hi := hI.2
    change (∫⁻ z in congruenceDomain N, ‖F z‖ₑ) < ⊤ at hi
    simpa only [Real.enorm_eq_ofReal (hn _)] using hi
  have hbound := invariant_lintegral_highStrip_le hN (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun g z => congrArg ENNReal.ofReal (hinv g z)) hb
  have htarget : IntegrableOn F (highStrip b) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in highStrip b, ‖F z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hn _)] using
      hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hsource)
  refine ⟨htarget, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal htarget (Filter.Eventually.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hn),
    ← ENNReal.ofReal_mul (show 0 ≤ 1 + Real.pi / ((N : ℝ) * b) by positivity)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg hn))).mp hbound

theorem smooth_energy_highStrip_bound {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, PeriodizationEnergy.energy F.val z) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  exact (invariant_integrable_highStrip_and_integral_le hN _
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable
    (PeriodizationEnergy.energy_nonneg _)
    (fun g z => congrArg Complex.re (dirichletDensity_smooth_invariant F F g z)) hE hb).2

end

end Erdos287.SpectralGap
