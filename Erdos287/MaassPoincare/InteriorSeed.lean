module

public import Erdos287.MaassPoincare.HorizontalPeriodization

@[expose] public section

namespace Erdos287.MaassPoincare

open Set
open scoped ContDiff Topology

lemma CoordinateSmooth.of_complex {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    CoordinateSmooth (fun z : UpperHalfPlane => g (z : ℂ)) := by
  intro z
  apply hg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

lemma compact_positive_coordinate_bounds {g : ℂ → ℂ} (hgc : HasCompactSupport g)
    (hpos : ∀ w ∈ tsupport g, 0 < w.im) :
    ∃ A b B : ℝ, 0 < b ∧
      (∀ z : UpperHalfPlane, g (z : ℂ) ≠ 0 → |z.re| ≤ A) ∧
      (∀ z : UpperHalfPlane, g (z : ℂ) ≠ 0 → b ≤ z.im ∧ z.im ≤ B) := by
  by_cases hK : (tsupport g).Nonempty
  · obtain ⟨w, hw, hmin⟩ := hgc.exists_isMinOn hK Complex.continuous_im.continuousOn
    obtain ⟨A, hA⟩ := hgc.bddAbove_image Complex.continuous_re.abs.continuousOn
    obtain ⟨B, hB⟩ := hgc.bddAbove_image Complex.continuous_im.continuousOn
    refine ⟨A, w.im, B, hpos w hw, ?_, ?_⟩
    · intro z hz
      exact hA ⟨(z : ℂ), subset_tsupport g hz, rfl⟩
    · intro z hz
      have hm := subset_tsupport g hz
      exact ⟨hmin hm, hB ⟨(z : ℂ), hm, rfl⟩⟩
  · refine ⟨0, 1, 1, by norm_num, ?_, ?_⟩ <;> intro z hz <;>
      exact False.elim (hK ⟨(z : ℂ), subset_tsupport g hz⟩)

/-- An actual smooth compact interior function periodized by the integer cusp stabilizer. -/
noncomputable def interiorPeriodicSeed (g : ℂ → ℂ) : UpperHalfPlane → ℂ :=
  horizontalPeriodization (fun z => g (z : ℂ))

/-- A genuine smooth compact interior function gives a genuine periodic Fourier seed with compact
positive-height support; its local sums and coordinate regularity are fully proved. -/
lemma interiorPeriodicSeed_properties {N : ℕ} {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N) :
    CoordinateSmooth (interiorPeriodicSeed g) ∧ Continuous (interiorPeriodicSeed g) ∧
      (∀ (h : effectiveInfinity N) z, interiorPeriodicSeed g (h • z) = interiorPeriodicSeed g z) ∧
      ∃ b B : ℝ, 0 < b ∧
        ∀ z, interiorPeriodicSeed g z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  have hpos : ∀ w ∈ tsupport g, 0 < w.im := by
    intro w hw
    obtain ⟨z, _, hz⟩ := hgs hw
    rw [← hz]
    exact z.im_pos
  obtain ⟨A, b, B, hb, hA, hB⟩ := compact_positive_coordinate_bounds hgc hpos
  have hs : CoordinateSmooth (interiorPeriodicSeed g) :=
    horizontalPeriodization_coordinateSmooth (CoordinateSmooth.of_complex hg) hA
  refine ⟨hs, hs.continuous, ?_, b, B, hb, ?_⟩
  · intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    rw [hk]
    exact horizontalPeriodization_translate _ k z
  · intro z hz
    exact horizontalPeriodization_height_support _ hB hz

end Erdos287.MaassPoincare
