module

public import Erdos287.SpectralGap.Hecke.DilationPullback
public import Erdos287.SpectralGap.SmoothCuspKernel

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem invariant_integrable_level_and_integral_le {N M : ℕ} (hM : 0 < M)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hpos : ∀ z, 0 ≤ F z)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) :
    IntegrableOn F (congruenceDomain M) ∧ (∫ z in congruenceDomain M, F z) ≤
      (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, F z := by
  have hb := invariant_lintegral_level_le_card hM (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun h z => congrArg ENNReal.ofReal (hinv h z))
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hpos)] at hb
  have hJ : IntegrableOn F (congruenceDomain M) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain M, ‖F z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hpos _)] using hb.trans_lt
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_ne_top.lt_top)
  refine ⟨hJ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall hpos),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg hpos))).mp hb

lemma effectiveGamma0_level_mono {N M : ℕ} (hNM : N ∣ M) : effectiveGamma0 M ≤ effectiveGamma0 N :=
  Subgroup.map_mono (gamma0_level_mono hNM)

def smoothLevelPullback {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N) :
    smoothL2Domain M := by
  have hMass := (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hbound := invariant_integrable_level_and_integral_le hM (fun z => ‖F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z)) hMass
  refine ⟨F.val, ?_, F.property.2.1, ?_⟩
  · intro h z
    exact F.property.1 ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z
  · exact (memLp_two_iff_integrable_sq_norm F.property.2.1.continuous.measurable.aestronglyMeasurable).mpr hbound.1

lemma smoothLevelPullback_mass_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N) :
    (∫ z in congruenceDomain M, ‖(smoothLevelPullback hNM hM F).val z‖ ^ 2) ≤
      (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hMass := (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  exact (invariant_integrable_level_and_integral_le hM (fun z => ‖F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z)) hMass).2

/-- The finite-level pullback preserves the actual Dirichlet domain, with its explicit bound
proved from the original geometric energy density. -/
theorem smoothLevelPullback_energy_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    IntegrableOn (PeriodizationEnergy.energy (smoothLevelPullback hNM hM F).val) (congruenceDomain M) ∧
      (∫ z in congruenceDomain M, PeriodizationEnergy.energy (smoothLevelPullback hNM hM F).val z) ≤
        (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  exact invariant_integrable_level_and_integral_le hM (PeriodizationEnergy.energy F.val)
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable (PeriodizationEnergy.energy_nonneg _)
    (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z)) hE

lemma levelPullback_smooth {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N) :
    levelPullback hNM hM (smoothL2Embedding N F) = smoothL2Embedding M (smoothLevelPullback hNM hM F) := by
  let G := smoothLevelPullback hNM hM F
  have hGm : Measurable (smoothSurfaceFunction G) :=
    measurable_from_quotient.mpr G.property.2.1.continuous.measurable
  have hq : levelRep hNM (smoothL2Embedding N F) =ᵐ[quotientArea M] smoothSurfaceFunction G := by
    change ∀ᵐ q ∂quotientArea M, levelRep hNM (smoothL2Embedding N F) q = smoothSurfaceFunction G q
    apply (ae_map_iff (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
      (measurableSet_eq_fun (levelRep_measurable hNM (smoothL2Embedding N F)) hGm)).mpr
    exact ae_restrict_of_ae (surfaceL2Lift_smooth_ae F)
  apply Lp.ext
  filter_upwards [levelPullback_coe_ae hNM hM (smoothL2Embedding N F), hq,
    (smoothSurfaceFunction_memLp G).coeFn_toLp] with q hu hq hG
  change smoothL2Embedding M G q = smoothSurfaceFunction G q at hG
  exact hu.trans (hq.trans hG.symm)

end

end Erdos287.SpectralGap.Hecke
