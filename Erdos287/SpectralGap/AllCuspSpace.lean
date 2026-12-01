module

public import Erdos287.SpectralGap.L2CuspPullback
public import Erdos287.MaassPoincare.SurfaceFriedrichs

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

/-- Genuine square-integrable height-only functions on the actual high cusp strip. -/
def stripHeightGenerators (b : ℝ) : Set (Lp ℂ 2 (volume.restrict (highStrip b))) :=
  {p | ∃ (φ : ℝ → ℂ) (_hφ : Measurable φ)
    (hLp : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))),
    p = hLp.toLp (fun z => φ z.im)}

/-- The actual constant-term-zero subspace of the high strip Hilbert space. -/
def stripCuspSpace (b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (highStrip b))) :=
  (Submodule.span ℂ (stripHeightGenerators b))ᗮ

lemma stripCuspSpace_isClosed (b : ℝ) :
    IsClosed (stripCuspSpace b : Set (Lp ℂ 2 (volume.restrict (highStrip b)))) :=
  (Submodule.span ℂ (stripHeightGenerators b)).isClosed_orthogonal

/-- The genuine common constant-term kernel in the original quotient `L²`, using every actual
integral modular cusp and every positive height. -/
def allCuspSurfaceSpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  ⨅ (g : SL(2, ℤ)) (b : {b : ℝ // 0 < b}),
    (stripCuspSpace b.val).comap (cuspLpPullback hN g b.property).toLinearMap

lemma mem_allCuspSurfaceSpace_iff {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    u ∈ allCuspSurfaceSpace hN ↔ ∀ (g : SL(2, ℤ)) (b : {b : ℝ // 0 < b}),
      cuspLpPullback hN g b.property u ∈ stripCuspSpace b.val := by
  simp only [allCuspSurfaceSpace, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma allCuspSurfaceSpace_isClosed {N : ℕ} (hN : 0 < N) :
    IsClosed (allCuspSurfaceSpace hN : Set (Lp ℂ 2 (quotientArea N))) := by
  have he : (allCuspSurfaceSpace hN : Set (Lp ℂ 2 (quotientArea N))) =
      ⋂ (g : SL(2, ℤ)), ⋂ (b : {b : ℝ // 0 < b}),
        (cuspLpPullback hN g b.property) ⁻¹' (stripCuspSpace b.val : Set _) := by
    ext u
    change u ∈ allCuspSurfaceSpace hN ↔ _
    simp only [mem_iInter, mem_preimage, mem_allCuspSurfaceSpace_iff]
    rfl
  rw [he]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro b
  exact (stripCuspSpace_isClosed b.val).preimage (cuspLpPullback hN g b.property).continuous

/-- The true common cusp-kernel preimage in the original Friedrichs form completion. -/
def allCuspFormSpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (SurfaceFormDomain hN) :=
  (allCuspSurfaceSpace hN).comap (surfaceEnergyEmbedding hN).j.toLinearMap

lemma allCuspFormSpace_isClosed {N : ℕ} (hN : 0 < N) :
    IsClosed (allCuspFormSpace hN : Set (SurfaceFormDomain hN)) :=
  (allCuspSurfaceSpace_isClosed hN).preimage (surfaceEnergyEmbedding hN).j.continuous

end

end Erdos287.SpectralGap
