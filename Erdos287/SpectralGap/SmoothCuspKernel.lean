module

public import Erdos287.SpectralGap.StripMeanProjection
public import Erdos287.SpectralGap.FormRellich

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma stripLp_mem_cusp_of_zeroMean {F : UpperHalfPlane → ℂ} {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    (hz : ∀ᵐ y ∂volume.restrict (Ici b), heightFourierCoefficient F 0 y = 0) :
    hLp.toLp F ∈ stripCuspSpace b := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  have hs : Submodule.span ℂ (stripHeightGenerators b) ≤ (innerSL ℂ (hLp.toLp F)).ker := by
    apply Submodule.span_le.mpr
    rintro p ⟨φ, hφ, hφLp, rfl⟩
    change inner ℂ (hLp.toLp F) (hφLp.toLp (fun z => φ z.im)) = 0
    rw [stripLp_inner_height hb hLp hφLp]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with y hy
    simp only [hy, map_zero, mul_zero, smul_zero, Pi.zero_apply]
  exact fun p hp => hs hp

lemma surfaceL2Lift_smooth_ae {N : ℕ} (F : smoothL2Domain N) :
    surfaceL2Lift (smoothL2Embedding N F) =ᵐ[volume] F.val := by
  have hq : surfaceL2MeasurableRep (smoothL2Embedding N F) =ᵐ[quotientArea N]
      smoothSurfaceFunction F := by
    filter_upwards [surfaceL2MeasurableRep_ae (smoothL2Embedding N F),
      (smoothSurfaceFunction_memLp F).coeFn_toLp] with q hq hF
    change smoothL2Embedding N F q = smoothSurfaceFunction F q at hF
    exact hq.symm.trans hF
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae hq] with z hz
  exact hz

lemma normalizedCuspLift_smooth_ae {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) : normalizedL2CuspLift hN g (smoothL2Embedding N F) =ᵐ[volume]
      modularCuspChart hN F g := by
  filter_upwards [(normalizedCuspAction_measurePreserving hN g).quasiMeasurePreserving.ae
    (surfaceL2Lift_smooth_ae F)] with z hz
  exact hz

lemma smoothCusp_memLp {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    MemLp (modularCuspChart hN F g) 2 (volume.restrict (highStrip b)) :=
  (memLp_two_iff_integrable_sq_norm
    (modularCuspChart_coordinateSmooth hN F g).continuous.measurable.aestronglyMeasurable).mpr
      (normalized_cusp_square_mass_bound hN F g hb).1

lemma cuspLpPullback_smooth {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    cuspLpPullback hN g hb (smoothL2Embedding N F) =
      (smoothCusp_memLp hN F g hb).toLp (modularCuspChart hN F g) := by
  apply Lp.ext
  have hae := ae_restrict_of_ae (s := highStrip b) (normalizedCuspLift_smooth_ae hN F g)
  filter_upwards [(normalizedL2CuspLift_memLp hN g (smoothL2Embedding N F) hb).coeFn_toLp,
    (smoothCusp_memLp hN F g hb).coeFn_toLp, hae] with z hu hF he
  exact hu.trans (he.trans hF.symm)

lemma smooth_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hcusp : IsAllCuspidal hN F) : smoothL2Embedding N F ∈ allCuspSurfaceSpace hN := by
  rw [mem_allCuspSurfaceSpace_iff]
  intro g b
  rw [cuspLpPullback_smooth]
  apply stripLp_mem_cusp_of_zeroMean b.property
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  exact hcusp g y (b.property.trans_le hy)

/-- The previously constructed genuine smooth-jet cusp form closure lies in the actual common
constant-term kernel of the original form completion. -/
lemma allCuspidalFormClosure_subset_allCuspFormSpace {N : ℕ} (hN : 0 < N) :
    allCuspidalFormClosure hN ⊆ (allCuspFormSpace hN : Set _) := by
  apply closure_minimal
  · intro v hv
    obtain ⟨F, hE, hcusp, he, hn⟩ := smoothAllCuspidalFormSet_value_and_norm hN hv
    change (surfaceEnergyEmbedding hN).j v ∈ allCuspSurfaceSpace hN
    rw [he]
    exact smooth_mem_allCuspSurfaceSpace hN F hcusp
  · exact allCuspFormSpace_isClosed hN

end

end Erdos287.SpectralGap
