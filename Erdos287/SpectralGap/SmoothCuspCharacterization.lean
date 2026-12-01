module

public import Erdos287.SpectralGap.SmoothCuspKernel
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma stripMean_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) :
    Continuous (stripMean F) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ((heightFourierCoefficient_contDiffOn hF 0).continuousOn.continuousAt
    (isOpen_Ioi.mem_nhds z.im_pos)).comp UpperHalfPlane.continuous_im.continuousAt

lemma zeroMean_of_stripLp_mem_cusp {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    (hc : hLp.toLp F ∈ stripCuspSpace b) :
    ∀ y, b < y → heightFourierCoefficient F 0 y = 0 := by
  let hp := stripMean_memLp hF hper hb
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  let p := hp.toLp (stripMean F)
  have hgen : p ∈ Submodule.span ℂ (stripHeightGenerators b) :=
    Submodule.subset_span ⟨heightFourierCoefficient F 0,
      heightFourierCoefficient_measurable hF.continuous.measurable 0, hp, rfl⟩
  have hi : inner ℂ (hLp.toLp F) p = 0 := (Submodule.mem_orthogonal' _ _).mp hc p hgen
  have he := stripMean_inner_eq_self hF hper hb hLp
  change inner ℂ (hLp.toLp F) p = inner ℂ p p at he
  have hz : p = 0 := inner_self_eq_zero.mp (he.symm.trans hi)
  have hae : stripMean F =ᵐ[volume.restrict (highStrip b)] 0 := by
    have hpAE := hp.coeFn_toLp
    change p =ᵐ[volume.restrict (highStrip b)] stripMean F at hpAE
    rw [hz] at hpAE
    exact hpAE.symm.trans (Lp.coeFn_zero _ _ _)
  let U : Set UpperHalfPlane := {z | 0 < z.re ∧ z.re < 1 ∧ b < z.im}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
      ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hsub : U ⊆ highStrip b := by rintro z ⟨hx, hx', hy⟩; exact ⟨⟨hx.le, hx'⟩, hy.le⟩
  have hpoint := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae)
    hU (stripMean_continuous hF).continuousOn continuousOn_const
  intro y hy
  let z := horocyclePoint (1 / 2) y (hb.trans hy)
  exact @hpoint z ⟨by norm_num [z, horocyclePoint], by norm_num [z, horocyclePoint], hy⟩

/-- The original closed all-cusp kernel agrees exactly with classical vanishing of every
normalised cusp constant term for genuine smooth representatives. -/
theorem smooth_mem_allCuspSurfaceSpace_iff {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) :
    smoothL2Embedding N F ∈ allCuspSurfaceSpace hN ↔ IsAllCuspidal hN F := by
  refine ⟨fun hc g y hy => ?_, smooth_mem_allCuspSurfaceSpace hN F⟩
  have hh := (mem_allCuspSurfaceSpace_iff hN _).mp hc g ⟨y / 2, half_pos hy⟩
  rw [cuspLpPullback_smooth] at hh
  exact zeroMean_of_stripLp_mem_cusp (modularCuspChart_coordinateSmooth hN F g)
    (modularCuspChart_periodic hN F g) (half_pos hy) (smoothCusp_memLp hN F g (half_pos hy)) hh
    y (half_lt_self hy)

end

end Erdos287.SpectralGap
