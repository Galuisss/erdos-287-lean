module

public import Erdos287.SpectralGap.NormalizedCuspPacking
public import Erdos287.SpectralGap.CuspPackingReal

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal MatrixGroups

noncomputable section

theorem normalized_chart_integrable_and_integral_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) (g : effectiveModular)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => F (g • (widthDilation hN • z))) (highStrip b) ∧
      (∫ z in highStrip b, F (g • (widthDilation hN • z))) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ∫ z in congruenceDomain N, F z := by
  have hbound := normalized_modular_chart_lintegral_highStrip_le hN (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun h z => congrArg ENNReal.ofReal (hinv h z)) g hb
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hn)] at hbound
  have ht : IntegrableOn (fun z => F (g • (widthDilation hN • z))) (highStrip b) := by
    refine ⟨(hF.comp ((measurable_const_smul g).comp
      (measurable_const_smul (widthDilation hN)))).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in highStrip b, ‖F (g • (widthDilation hN • z))‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hn _)] using hbound.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  refine ⟨ht, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ht (Filter.Eventually.of_forall (fun z => hn _)),
    ← ENNReal.ofReal_mul (show 0 ≤ (N : ℝ) * (1 + Real.pi / ((N : ℝ) * b)) by positivity)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hn))).mp hbound

lemma modularCuspChart_energy {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    (z : UpperHalfPlane) :
    PeriodizationEnergy.energy (modularCuspChart hN F g) z =
      PeriodizationEnergy.energy F.val (g • (widthDilation hN • z)) := by
  have hG := F.property.2.1.mobius g
  have hD := dirichletDensity_realMobius (f := fun w => F.val (g • w)) (h := fun w => F.val (g • w))
    (widthDilation hN) z ((hG (widthDilation hN • z)).differentiableAt (by simp))
    ((hG (widthDilation hN • z)).differentiableAt (by simp))
  have hg := dirichletDensity_mobius (f := F.val) (h := F.val) g (widthDilation hN • z)
    ((F.property.2.1 _).differentiableAt (by simp)) ((F.property.2.1 _).differentiableAt (by simp))
  exact congrArg Complex.re (hD.trans hg)

/-- Every genuine normalized cusp chart has finite `L²` mass, with an explicit bound from the
original congruence-surface mass. -/
theorem normalized_cusp_square_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖modularCuspChart hN F g z‖ ^ 2) (highStrip b) ∧
      (∫ z in highStrip b, ‖modularCuspChart hN F g z‖ ^ 2) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
          ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  simpa only [effectiveProjection_smul, modularCuspChart] using
    normalized_chart_integrable_and_integral_le hN (fun z => ‖F.val z‖ ^ 2)
      (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
      (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z))
      ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2)
      (effectiveProjection g) hb

/-- All cusp charts retain actual finite Dirichlet energy with the same explicit packing factor. -/
theorem normalized_cusp_energy_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (PeriodizationEnergy.energy (modularCuspChart hN F g)) (highStrip b) ∧
      (∫ z in highStrip b, PeriodizationEnergy.energy (modularCuspChart hN F g) z) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  rw [show PeriodizationEnergy.energy (modularCuspChart hN F g) =
    (fun z => PeriodizationEnergy.energy F.val (g • (widthDilation hN • z))) from
      funext (modularCuspChart_energy hN F g)]
  simpa only [effectiveProjection_smul] using normalized_chart_integrable_and_integral_le hN
    (PeriodizationEnergy.energy F.val) (PeriodizationEnergy.energy_continuous F.property.2.1).measurable
    (PeriodizationEnergy.energy_nonneg _) (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z))
    hE (effectiveProjection g) hb

end

end Erdos287.SpectralGap
