module

public import Erdos287.SpectralGap.GlobalRellich

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

/-- The genuine original quotient-to-fundamental-domain pullback, as a complex linear isometry. -/
def surfaceDomainInclusion (N : ℕ) :
    Lp ℂ 2 (quotientArea N) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (surfaceProjection N) (surfaceProjection_measurePreserving N)

lemma surfaceDomainInclusion_smooth {N : ℕ} (F : smoothL2Domain N) :
    surfaceDomainInclusion N (smoothL2Embedding N F) = domainValue F := by
  apply Lp.ext
  have hrep := (surfaceProjection_measurePreserving N).quasiMeasurePreserving.ae
    (smoothSurfaceFunction_memLp F).coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving (smoothL2Embedding N F)
    (surfaceProjection_measurePreserving N), hrep, F.property.2.2.coeFn_toLp] with z hz hF hd
  change domainValue F z = F.val z at hd
  change smoothL2Embedding N F (surfaceProjection N z) = smoothSurfaceFunction F (surfaceProjection N z) at hF
  change surfaceDomainInclusion N (smoothL2Embedding N F) z = smoothL2Embedding N F (surfaceProjection N z) at hz
  rw [hz, hF, smoothSurfaceFunction_projection, hd]

def allCuspidalSurfaceFamily {N : ℕ} (hN : 0 < N) (C D : ℝ) : Set (Lp ℂ 2 (quotientArea N)) :=
  {u | ∃ F : smoothL2Domain N, u = smoothL2Embedding N F ∧ IsAllCuspidal hN F ∧
    (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
    IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
    (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}

lemma image_allCuspidalSurfaceFamily {N : ℕ} (hN : 0 < N) (C D : ℝ) :
    surfaceDomainInclusion N '' allCuspidalSurfaceFamily hN C D = allCuspidalDomainFamily hN C D := by
  ext u
  constructor
  · rintro ⟨v, ⟨F, rfl, hcusp, hmass, hE, henergy⟩, rfl⟩
    rw [surfaceDomainInclusion_smooth]
    exact ⟨F, rfl, hcusp, hmass, hE, henergy⟩
  · rintro ⟨F, rfl, hcusp, hmass, hE, henergy⟩
    exact ⟨smoothL2Embedding N F, ⟨F, rfl, hcusp, hmass, hE, henergy⟩, surfaceDomainInclusion_smooth F⟩

/-- Actual global Rellich compactness in the original quotient-area `L²`, retaining precisely the
all-cusp condition on genuine smooth representatives. -/
theorem isCompact_closure_allCuspidalSurfaceFamily {N : ℕ} (hN : 0 < N)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IsCompact (closure (allCuspidalSurfaceFamily hN C D)) := by
  have hd := (isCompact_closure_allCuspidalDomainFamily hN hC hD).totallyBounded.subset subset_closure
  rw [← image_allCuspidalSurfaceFamily hN C D] at hd
  have hs : TotallyBounded (allCuspidalSurfaceFamily hN C D) :=
    (totallyBounded_image_iff (surfaceDomainInclusion N).isometry.isUniformInducing).mp hd
  exact hs.closure.isCompact_of_isClosed isClosed_closure

end

end Erdos287.SpectralGap
