module

public import Erdos287.MaassPoincare.OpenSmoothDensity
public import Erdos287.MaassPoincare.SurfaceL2

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

noncomputable section

/-- The actual congruence fundamental domain in the complex coordinate plane. -/
def complexCongruenceDomain (N : ℕ) : Set ℂ := UpperHalfPlane.coe '' congruenceDomain N

lemma isOpen_complexCongruenceDomain (N : ℕ) : IsOpen (complexCongruenceDomain N) :=
  UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (isOpen_congruenceDomain N)

/-- The genuine coordinate inclusion of the open matrix fundamental domain into the upper half-plane. -/
def fdCoordinateInclusion (N : ℕ) (w : complexCongruenceDomain N) : UpperHalfPlane :=
  ⟨w.val, by
    obtain ⟨z, _, hz⟩ := w.property
    rw [← hz]
    exact z.im_pos⟩

@[simp] lemma coe_fdCoordinateInclusion (N : ℕ) (w : complexCongruenceDomain N) :
    (fdCoordinateInclusion N w : ℂ) = w.val := rfl

lemma isOpenEmbedding_fdCoordinateInclusion (N : ℕ) : IsOpenEmbedding (fdCoordinateInclusion N) := by
  apply Topology.IsOpenEmbedding.of_comp (fdCoordinateInclusion N) UpperHalfPlane.isOpenEmbedding_coe
  exact (isOpen_complexCongruenceDomain N).isOpenEmbedding_subtypeVal

lemma range_fdCoordinateInclusion (N : ℕ) : range (fdCoordinateInclusion N) = congruenceDomain N := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨u, hu, he⟩ := w.property
    have hz : fdCoordinateInclusion N w = u := UpperHalfPlane.ext he.symm
    rwa [hz]
  · intro hz
    exact ⟨⟨(z : ℂ), z, hz, rfl⟩, rfl⟩

/-- True hyperbolic area on the actual open complex fundamental-domain subtype. -/
def coordinateDomainArea (N : ℕ) : Measure (complexCongruenceDomain N) :=
  (volume : Measure UpperHalfPlane).comap (fdCoordinateInclusion N)

instance (N : ℕ) : (coordinateDomainArea N).Regular :=
  Measure.Regular.comap' (volume : Measure UpperHalfPlane) (isOpenEmbedding_fdCoordinateInclusion N)

lemma fdCoordinateInclusion_measurePreserving (N : ℕ) :
    MeasurePreserving (fdCoordinateInclusion N) (coordinateDomainArea N)
      (volume.restrict (congruenceDomain N)) := by
  refine ⟨(isOpenEmbedding_fdCoordinateInclusion N).measurableEmbedding.measurable, ?_⟩
  rw [coordinateDomainArea, (isOpenEmbedding_fdCoordinateInclusion N).measurableEmbedding.map_comap,
    range_fdCoordinateInclusion]

lemma surfaceProjection_measurePreserving (N : ℕ) :
    MeasurePreserving (surfaceProjection N) (volume.restrict (congruenceDomain N)) (quotientArea N) :=
  ⟨measurable_quotient_mk'', rfl⟩

/-- Every true quotient `L²` vector admits arbitrarily close ambient `C∞` compact approximants
whose entire topological support lies in the actual open matrix fundamental domain. -/
lemma exists_smooth_compact_fundamentalDomain {N : ℕ} (f : Lp ℂ 2 (quotientArea N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ complexCongruenceDomain N ∧
      MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N) ∧
      eLpNorm ((fun w : complexCongruenceDomain N =>
        f (surfaceProjection N (fdCoordinateInclusion N w))) - fun w => g w.val)
        2 (coordinateDomainArea N) ≤ ENNReal.ofReal ε := by
  have hp : MemLp (fun z => f (surfaceProjection N z)) 2 (volume.restrict (congruenceDomain N)) :=
    (Lp.memLp f).comp_measurePreserving (surfaceProjection_measurePreserving N)
  have hc : MemLp (fun w : complexCongruenceDomain N =>
      f (surfaceProjection N (fdCoordinateInclusion N w))) 2 (coordinateDomainArea N) :=
    hp.comp_measurePreserving (fdCoordinateInclusion_measurePreserving N)
  exact exists_smooth_compact_inside_open (isOpen_complexCongruenceDomain N) (coordinateDomainArea N) hc hε

end

end Erdos287.MaassPoincare
