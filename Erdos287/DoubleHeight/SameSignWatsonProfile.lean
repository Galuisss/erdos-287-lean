import Erdos287.DoubleHeight.SameSignWatsonGeometry

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

def cutoffSameSignWatsonProfile (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  ∫ s : ℝ, (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (φ (geometricWatsonP x s) * ∫ d : ℝ, watsonCutoff (d / D) *
      Complex.exp (Complex.I * (s : ℂ) *
        (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ)))

theorem doubleGeometricProfile_cutoffWatson_sameSign {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    doubleGeometricProfile (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x =
      cutoffSameSignWatsonProfile φ D x := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → -(logWindowRadius A C + 1) ≤ r ∧ r ≤ logWindowRadius A C + 1 :=
    fun _ hr ↦ logWindow_support hr
  have hχone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ u = 1 := by
    intro u v huv
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  have hψone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ v = 1 := by
    intro u v huv
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  rw [doubleGeometricProfile_eq_swapped_positive _ hc hc hs hs hχone hψone _ _ hx]
  simp_rw [integral_doubleGeometricKernel_cutoffWatson_sameSign hφ hl hD hcut hx]
  rfl

end
end Erdos287.DoubleHeight
