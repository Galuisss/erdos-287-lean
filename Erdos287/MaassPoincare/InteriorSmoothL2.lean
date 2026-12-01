module

public import Erdos287.MaassPoincare.InteriorPeriodization

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

lemma memLp_interior_coordinate_function {N : ℕ} {g : ℂ → ℂ} (hg : Continuous g)
    (hgm : MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N)) :
    MemLp (fun z : UpperHalfPlane => g (z : ℂ)) 2 (volume.restrict (congruenceDomain N)) := by
  have hmp := fdCoordinateInclusion_measurePreserving N
  have hmeas : AEStronglyMeasurable (fun z : UpperHalfPlane => g (z : ℂ))
      (Measure.map (fdCoordinateInclusion N) (coordinateDomainArea N)) := by
    rw [hmp.map_eq]
    exact (hg.comp UpperHalfPlane.continuous_coe).aestronglyMeasurable
  have hm := (memLp_map_measure_iff hmeas hmp.aemeasurable).mpr
    (show MemLp ((fun z : UpperHalfPlane => g (z : ℂ)) ∘ fdCoordinateInclusion N)
      2 (coordinateDomainArea N) from hgm)
  rwa [hmp.map_eq] at hm

/-- Actual square-integrable smooth automorphic periodization of an interior coordinate function. -/
def interiorSmoothL2 {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N)
    (hgm : MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N)) :
    smoothL2Domain N := by
  obtain ⟨hs, hi, he⟩ := interiorPeriodization_properties hN hgc hg hgs
  refine ⟨PoincareBound.periodization N (interiorPeriodicSeed g), hi, hs, ?_⟩
  have hm := memLp_interior_coordinate_function hg.continuous hgm
  apply hm.ae_eq
  filter_upwards [ae_restrict_mem (isOpen_congruenceDomain N).measurableSet] with z hz
  exact (he z hz).symm

@[simp] lemma interiorSmoothL2_on_domain {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N)
    (hgm : MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N))
    {z : UpperHalfPlane} (hz : z ∈ congruenceDomain N) :
    (interiorSmoothL2 hN hgc hg hgs hgm).val z = g (z : ℂ) :=
  (interiorPeriodization_properties hN hgc hg hgs).2.2 z hz

/-- Exact quotient `L²` error expressed in the actual open fundamental-domain coordinate measure. -/
lemma edist_smoothL2Embedding_eq_coordinate {N : ℕ} (f : Lp ℂ 2 (quotientArea N)) (h : smoothL2Domain N) :
    edist f (smoothL2Embedding N h) =
      eLpNorm (fun w : complexCongruenceDomain N =>
        f (surfaceProjection N (fdCoordinateInclusion N w)) - h.val (fdCoordinateInclusion N w))
        2 (coordinateDomainArea N) := by
  rw [Lp.edist_def]
  have he : eLpNorm (⇑f - ⇑(smoothL2Embedding N h)) 2 (quotientArea N) =
      eLpNorm (fun u => f u - smoothSurfaceFunction h u) 2 (quotientArea N) := by
    apply eLpNorm_congr_ae
    filter_upwards [(smoothSurfaceFunction_memLp h).coeFn_toLp] with u hu
    change (smoothL2Embedding N h) u = smoothSurfaceFunction h u at hu
    exact congrArg (fun v => f u - v) hu
  rw [he]
  have hm := (Lp.memLp f).aestronglyMeasurable.sub (smoothSurfaceFunction_memLp h).aestronglyMeasurable
  have hh := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hm
    ((surfaceProjection_measurePreserving N).comp (fdCoordinateInclusion_measurePreserving N))
  exact hh.symm

/-- Every actual quotient `L²` vector is approximated by genuine smooth automorphic vectors obtained
from compact functions inside the proved matrix fundamental domain. -/
lemma exists_interiorSmoothL2_edist_le {N : ℕ} (hN : 0 < N) (f : Lp ℂ 2 (quotientArea N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : smoothL2Domain N, edist f (smoothL2Embedding N h) ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hgc, hg, hgs, hgm, he⟩ := exists_smooth_compact_fundamentalDomain f hε
  refine ⟨interiorSmoothL2 hN hgc hg hgs hgm, ?_⟩
  rw [edist_smoothL2Embedding_eq_coordinate]
  have hdom (w : complexCongruenceDomain N) : fdCoordinateInclusion N w ∈ congruenceDomain N := by
    rw [← range_fdCoordinateInclusion]
    exact mem_range_self w
  have hEq : (fun w : complexCongruenceDomain N =>
      f (surfaceProjection N (fdCoordinateInclusion N w)) -
        (interiorSmoothL2 hN hgc hg hgs hgm).val (fdCoordinateInclusion N w)) =
      (fun w : complexCongruenceDomain N => f (surfaceProjection N (fdCoordinateInclusion N w))) -
        (fun w : complexCongruenceDomain N => g w.val) := by
    funext w
    rw [interiorSmoothL2_on_domain hN hgc hg hgs hgm (hdom w)]
    rfl
  rw [hEq]
  exact he

/-- The actual smooth automorphic `L²` domain is dense in the true quotient Hilbert space. -/
lemma smoothL2Embedding_denseRange {N : ℕ} (hN : 0 < N) : DenseRange (smoothL2Embedding N) := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  obtain ⟨h, he⟩ := exists_interiorSmoothL2_edist_le hN f (show 0 < ε / 2 by positivity)
  refine ⟨h, lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)⟩
  rw [Lp.edist_dist] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

end

end Erdos287.MaassPoincare
