module

public import Erdos287.SpectralGap.PeriodicCompactBounds
public import Erdos287.SpectralGap.DomainApproximation
public import Erdos287.SpectralGap.CompactApproximation
public import Erdos287.SpectralGap.FormJetGreen
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Restriction to a measurable compact core in the original fundamental-domain model. -/
def domainCoreCut {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K) :
    Lp ℂ 2 (volume.restrict (congruenceDomain N)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (congruenceDomain N)) := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  exact (ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (congruenceDomain N)) ∞ 2 2 c

lemma domainCoreCut_coe {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K)
    (u : Lp ℂ 2 (volume.restrict (congruenceDomain N))) :
    domainCoreCut hN K hK u =ᵐ[volume.restrict (congruenceDomain N)] K.indicator u := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) c u
  filter_upwards [hh, indicatorConstLp_coeFn (p := ∞) (hs := hK)
    (hμs := measure_ne_top (volume.restrict (congruenceDomain N)) K) (c := (1 : ℂ))] with z hz hc
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 c u) z = _
  rw [hz, hc, ContinuousLinearMap.mul_apply']
  by_cases h : z ∈ K <;> simp [Set.indicator, h]

lemma domainCoreCut_smooth_error_le {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {K : Set UpperHalfPlane} (hK : IsCompact K)
    (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    ‖domainCoreCut hN K hK.measurableSet (domainValue F) -
      domainCoreApproximation hN K hK.measurableSet g‖ ^ 2 ≤
        ∫ z in K, ‖F.val z - g z‖ ^ 2 := by
  let u := domainCoreCut hN K hK.measurableSet (domainValue F) -
    domainCoreApproximation hN K hK.measurableSet g
  have hu : u =ᵐ[volume.restrict (congruenceDomain N)] K.indicator (fun z => F.val z - g z) := by
    filter_upwards [Lp.coeFn_sub (domainCoreCut hN K hK.measurableSet (domainValue F))
      (domainCoreApproximation hN K hK.measurableSet g),
      domainCoreCut_coe hN K hK.measurableSet (domainValue F), F.property.2.2.coeFn_toLp,
      domainCoreApproximation_coe hN K hK.measurableSet g] with z hz hc hF hg
    change domainValue F z = F.val z at hF
    rw [hz, Pi.sub_apply, hc, hg]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk, hF]
  have hn : (fun z => ‖u z‖ ^ 2) =ᵐ[volume.restrict (congruenceDomain N)]
      K.indicator (fun z => ‖F.val z - g z‖ ^ 2) := by
    filter_upwards [hu] with z hz
    rw [hz]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk]
  change ‖u‖ ^ 2 ≤ _
  rw [PoincareBound.l2_norm_sq_eq_integral, integral_congr_ae hn,
    integral_indicator hK.measurableSet, Measure.restrict_restrict hK.measurableSet]
  exact setIntegral_mono_set
    (((F.property.2.1.continuous.sub g.continuous).norm.pow 2).continuousOn.integrableOn_compact hK)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun z (hz : z ∈ K ∩ congruenceDomain N) => hz.1))

lemma domainCoreCut_smooth_norm_sq {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (K : Set UpperHalfPlane) (hK : MeasurableSet K) :
    ‖domainCoreCut hN K hK (domainValue F)‖ ^ 2 =
      ∫ z in K ∩ congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hn : (fun z => ‖domainCoreCut hN K hK (domainValue F) z‖ ^ 2) =ᵐ[
      volume.restrict (congruenceDomain N)] K.indicator (fun z => ‖F.val z‖ ^ 2) := by
    filter_upwards [domainCoreCut_coe hN K hK (domainValue F), F.property.2.2.coeFn_toLp] with z hc hF
    change domainValue F z = F.val z at hF
    rw [hc]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk, hF]
  rw [PoincareBound.l2_norm_sq_eq_integral, integral_congr_ae hn,
    integral_indicator hK, Measure.restrict_restrict hK]

/-- Actual compact-core observation of the full original form completion. -/
def surfaceFormCoreRestriction {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane)
    (hK : MeasurableSet K) :
    SurfaceFormDomain hN →L[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  (domainCoreCut hN K hK).comp ((surfaceDomainInclusion N).toContinuousLinearMap.comp
    (surfaceEnergyEmbedding hN).j)

end

end Erdos287.MaassPoincare.SmallBandCompactness
