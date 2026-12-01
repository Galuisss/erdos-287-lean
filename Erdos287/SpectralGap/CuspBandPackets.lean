module

public import Erdos287.SpectralGap.AllCuspResolvent
public import Erdos287.SpectralGap.BoundedSpectralFinite

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma surface_band_projection_idempotent {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have he := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isIdempotentElem.eq
  exact he

/-- The actual original bounded PVM packet, with values in the proved finite-dimensional
cuspidal spectral space. -/
def allCuspBandPacket {N : ℕ} (hN : 0 < N) (T : ℝ) :
    allCuspSurfaceSpace hN →L[ℂ] allCuspBoundedSpectralSpace hN T :=
  ((surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc).domRestrict
    (allCuspSurfaceSpace hN)).codRestrict (allCuspBoundedSpectralSpace hN T) (fun u => by
      refine ⟨surfaceSpectralProjection_mem_allCuspSurfaceSpace hN (Icc 0 T) measurableSet_Icc u.val u.property, ?_⟩
      change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val) -
          surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val = 0
      rw [surface_band_projection_idempotent, sub_self])

lemma allCuspBandPacket_surjective {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Function.Surjective (allCuspBandPacket hN T) := by
  intro v
  refine ⟨⟨v.val, v.property.1⟩, ?_⟩
  apply Subtype.ext
  have hv := v.property.2
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v.val - v.val = 0 at hv
  exact sub_eq_zero.mp hv

/-- Every actual bounded surface PVM projection has finite-dimensional image on the genuine
all-cusp Hilbert subspace. -/
theorem finiteDimensional_surfaceBandProjection_allCusp {N : ℕ} (hN : 0 < N) (T : ℝ) :
    FiniteDimensional ℂ ((allCuspSurfaceSpace hN).map
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc).toLinearMap) := by
  letI := finiteDimensional_allCuspBoundedSpectralSpace hN T
  apply Submodule.finiteDimensional_of_le (S₂ := allCuspBoundedSpectralSpace hN T)
  rintro v ⟨u, hu, rfl⟩
  exact (allCuspBandPacket hN T ⟨u, hu⟩).property

end

end Erdos287.SpectralGap
