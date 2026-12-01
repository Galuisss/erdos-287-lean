module

public import Erdos287.SpectralGap.BoxL2
public import Erdos287.HolomorphicSieve.Area
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

lemma domainMeasure_isFinite {N : ℕ} (hN : 0 < N) :
    IsFiniteMeasure (volume.restrict (congruenceDomain N)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact ⟨by simpa only [Measure.restrict_apply_univ] using HolomorphicSieve.volume_congruenceDomain_lt_top N⟩

def domainValue {N : ℕ} (F : smoothL2Domain N) : Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  F.property.2.2.toLp F.val

/-- Genuine bounded linear truncation to a measurable compact core, applied to actual bounded
continuous approximants in the original fundamental-domain `L²`. -/
def domainCoreApproximation {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K) :
    BoundedContinuousFunction UpperHalfPlane ℂ →L[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  exact ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (congruenceDomain N)) ∞ 2 2 c).comp
    (BoundedContinuousFunction.toLp 2 (volume.restrict (congruenceDomain N)) ℂ)

lemma domainCoreApproximation_coe {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K)
    (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    domainCoreApproximation hN K hK g =ᵐ[volume.restrict (congruenceDomain N)] K.indicator g := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) c
    (BoundedContinuousFunction.toLp 2 (volume.restrict (congruenceDomain N)) ℂ g)
  filter_upwards [hh, indicatorConstLp_coeFn (p := ∞) (hs := hK)
    (hμs := measure_ne_top (volume.restrict (congruenceDomain N)) K) (c := (1 : ℂ)),
    BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (congruenceDomain N)) ℂ g] with z hz hc hg
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 c
    (BoundedContinuousFunction.toLp 2 (volume.restrict (congruenceDomain N)) ℂ g)) z = _
  rw [hz, hc, hg, ContinuousLinearMap.mul_apply']
  by_cases h : z ∈ K <;> simp [Set.indicator, h]

/-- Exact original-domain approximation is controlled by its error on the actual compact core and
the genuine mass outside that core. -/
theorem domainCoreApproximation_error_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {K : Set UpperHalfPlane} (hK : IsCompact K) (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    ‖domainValue F - domainCoreApproximation hN K hK.measurableSet g‖ ^ 2 ≤
      (∫ z in K, ‖F.val z - g z‖ ^ 2) + ∫ z in congruenceDomain N \ K, ‖F.val z‖ ^ 2 := by
  classical
  let u := domainValue F - domainCoreApproximation hN K hK.measurableSet g
  have huc : u =ᵐ[volume.restrict (congruenceDomain N)]
      fun z => if z ∈ K then F.val z - g z else F.val z := by
    filter_upwards [Lp.coeFn_sub (domainValue F) (domainCoreApproximation hN K hK.measurableSet g),
      F.property.2.2.coeFn_toLp, domainCoreApproximation_coe hN K hK.measurableSet g] with z hz hF hg
    change domainValue F z = F.val z at hF
    rw [hz, Pi.sub_apply, hF, hg]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk]
  have hi : Integrable (fun z => ‖u z‖ ^ 2) (volume.restrict (congruenceDomain N)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hleft : (∫ z in K, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
      ∫ z in K ∩ congruenceDomain N, ‖F.val z - g z‖ ^ 2 := by
    have he : (∫ z in K, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
        ∫ z in K, ‖F.val z - g z‖ ^ 2 ∂volume.restrict (congruenceDomain N) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae huc, ae_restrict_mem hK.measurableSet] with z hz hk
      rw [hz, if_pos hk]
    rw [he, Measure.restrict_restrict hK.measurableSet]
  have hright : (∫ z in Kᶜ, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
      ∫ z in congruenceDomain N \ K, ‖F.val z‖ ^ 2 := by
    have he : (∫ z in Kᶜ, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
        ∫ z in Kᶜ, ‖F.val z‖ ^ 2 ∂volume.restrict (congruenceDomain N) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae huc, ae_restrict_mem hK.measurableSet.compl] with z hz hk
      rw [hz, if_neg hk]
    have hs : Kᶜ ∩ congruenceDomain N = congruenceDomain N \ K := by
      ext z
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
    rw [he, Measure.restrict_restrict hK.measurableSet.compl, hs]
  rw [PoincareBound.l2_norm_sq_eq_integral, ← integral_add_compl hK.measurableSet hi, hleft, hright]
  apply add_le_add _ le_rfl
  exact setIntegral_mono_set
    (((F.property.2.1.continuous.sub g.continuous).norm.pow 2).continuousOn.integrableOn_compact hK)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun z (hz : z ∈ K ∩ congruenceDomain N) => hz.1))

end

end Erdos287.SpectralGap
