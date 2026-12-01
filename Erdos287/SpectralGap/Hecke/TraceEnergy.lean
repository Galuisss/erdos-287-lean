module

public import Erdos287.SpectralGap.Hecke.LevelDegree
public import Erdos287.SpectralGap.Hecke.FiniteEnergy

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare TauCetiPort.Hecke
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma relative_density_integrable_bound {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (H G : UpperHalfPlane → ℝ)
    (hH : Measurable H) (hG : Measurable G) (hH0 : ∀ z, 0 ≤ H z) (hG0 : ∀ z, 0 ≤ G z)
    (hinv : ∀ (h : effectiveGamma0 M) z, H (h • z) = H z)
    (hI : IntegrableOn H (congruenceDomain M)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z, G z ≤ C * ∑ q : EffectiveLevelIndex N M, H ((q.out : effectiveModular)⁻¹ • z)) :
    IntegrableOn G (congruenceDomain N) ∧ (∫ z in congruenceDomain N, G z) ≤
      C * ∫ z in congruenceDomain M, H z := by
  have hp (z : UpperHalfPlane) : ENNReal.ofReal (G z) ≤ ENNReal.ofReal C *
      ∑' q : EffectiveLevelIndex N M, ENNReal.ofReal (H ((q.out : effectiveModular)⁻¹ • z)) := by
    apply (ENNReal.ofReal_le_ofReal (hbound z)).trans_eq
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hH0 _), tsum_fintype]
  have hb : (∫⁻ z in congruenceDomain N, ENNReal.ofReal (G z)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ z in congruenceDomain M, H z) := by
    calc
      _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal C *
          ∑' q : EffectiveLevelIndex N M, ENNReal.ofReal (H ((q.out : effectiveModular)⁻¹ • z)) := lintegral_mono hp
      _ = ENNReal.ofReal C * ∫⁻ z in congruenceDomain M, ENNReal.ofReal (H z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_relative_trace hNM _ hH.ennreal_ofReal
            (fun h z => congrArg ENNReal.ofReal (hinv h z))]
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hH0)]
  have hJ : IntegrableOn G (congruenceDomain N) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain N, ‖G z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hG0 _)] using hb.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  refine ⟨hJ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall hG0),
    ← ENNReal.ofReal_mul hC] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg hH0))).mp hb

lemma relativeTrace_coordinateSmooth {N M : ℕ} [Fintype (EffectiveLevelIndex N M)]
    {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) : CoordinateSmooth (relativeTrace N M F) := by
  have he : relativeTrace N M F = fun z => ∑ q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z) := by
    funext z
    exact tsum_fintype _
  rw [he]
  intro z
  exact ContDiffAt.sum (fun q _ => effective_coordinateSmooth hF ((q.out : effectiveModular)⁻¹) z)

theorem relativeTrace_mass_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M) :
    IntegrableOn (fun z => ‖relativeTrace N M F.val z‖ ^ 2) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, ‖relativeTrace N M F.val z‖ ^ 2) ≤
        (levelDegree N M : ℝ) * ∫ z in congruenceDomain M, ‖F.val z‖ ^ 2 := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  apply relative_density_integrable_bound hNM
    (fun z => ‖F.val z‖ ^ 2) (fun z => ‖relativeTrace N M F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable
    ((relativeTrace_coordinateSmooth F.property.2.1).continuous.norm.pow 2).measurable
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z))
    ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2)
    (Nat.cast_nonneg _)
  intro z
  have hh := PeriodizationEnergy.norm_sum_sq_le_card_sum_sq Finset.univ
    (fun q : EffectiveLevelIndex N M => F.val ((q.out : effectiveModular)⁻¹ • z))
  simpa only [relativeTrace, tsum_fintype, Finset.card_univ, levelDegree, Nat.card_eq_fintype_card] using hh

def smoothLevelTrace {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M) : smoothL2Domain N := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  exact ⟨relativeTrace N M F.val, relativeTrace_invariant F.val F.property.1,
    relativeTrace_coordinateSmooth F.property.2.1,
    (memLp_two_iff_integrable_sq_norm (relativeTrace_coordinateSmooth F.property.2.1).continuous.measurable.aestronglyMeasurable).mpr
      (relativeTrace_mass_bound hNM hM F).1⟩

theorem smoothLevelTrace_energy_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain M)) :
    IntegrableOn (PeriodizationEnergy.energy (smoothLevelTrace hNM hM F).val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, PeriodizationEnergy.energy (smoothLevelTrace hNM hM F).val z) ≤
        (levelDegree N M : ℝ) * ∫ z in congruenceDomain M, PeriodizationEnergy.energy F.val z := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  apply relative_density_integrable_bound hNM (PeriodizationEnergy.energy F.val)
    (PeriodizationEnergy.energy (relativeTrace N M F.val))
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable
    (PeriodizationEnergy.energy_continuous (relativeTrace_coordinateSmooth F.property.2.1)).measurable
    (PeriodizationEnergy.energy_nonneg _) (PeriodizationEnergy.energy_nonneg _)
    (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z)) hE (Nat.cast_nonneg _)
  intro z
  have hh := energy_finset_sum_le Finset.univ
    (fun q : EffectiveLevelIndex N M => fun w => F.val ((q.out : effectiveModular)⁻¹ • w))
    (fun q _ => effective_coordinateSmooth F.property.2.1 ((q.out : effectiveModular)⁻¹)) z
  simp_rw [energy_effective F.property.2.1] at hh
  have he : relativeTrace N M F.val = fun w => ∑ q : EffectiveLevelIndex N M,
      F.val ((q.out : effectiveModular)⁻¹ • w) := by
    funext w
    exact tsum_fintype _
  rw [he]
  simpa only [Finset.card_univ, levelDegree, Nat.card_eq_fintype_card] using hh

end

end Erdos287.SpectralGap.Hecke
