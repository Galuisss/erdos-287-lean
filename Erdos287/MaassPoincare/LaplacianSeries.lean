module

public import Erdos287.MaassPoincare.LaplacianSeed

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff Topology

lemma complexMk_horizontal_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => (⟨x, a⟩ : ℂ)) := by
  have he : (fun x : ℝ => (⟨x, a⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (a : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact Complex.ofRealCLM.contDiff.add contDiff_const

lemma complexMk_vertical_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => (⟨a, y⟩ : ℂ)) := by
  have he : (fun y : ℝ => (⟨a, y⟩ : ℂ)) = fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp
  rw [he]
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

lemma horizontal_path_tendsto (z : UpperHalfPlane) :
    Filter.Tendsto (fun x : ℝ => UpperHalfPlane.ofComplex ⟨x, z.im⟩) (𝓝 z.re) (𝓝 z) := by
  have he : (fun x : ℝ => UpperHalfPlane.ofComplex ⟨x, z.im⟩) =
      fun x => horocyclePoint x z.im z.im_pos := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, z.im⟩ : ℂ)) z.im_pos]
    rfl
  rw [he]
  have hh : Filter.Tendsto (fun x => horocyclePoint x z.im z.im_pos) (𝓝 z.re)
      (𝓝 (horocyclePoint z.re z.im z.im_pos)) := (horocyclePoint_continuous z.im_pos).continuousAt
  have hz : horocyclePoint z.re z.im z.im_pos = z := by apply UpperHalfPlane.ext; rfl
  rwa [hz] at hh

lemma vertical_path_tendsto (z : UpperHalfPlane) :
    Filter.Tendsto (fun y : ℝ => UpperHalfPlane.ofComplex ⟨z.re, y⟩) (𝓝 z.im) (𝓝 z) := by
  have houter : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
  change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
    (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at houter
  rw [UpperHalfPlane.ofComplex_apply] at houter
  have hinner : Filter.Tendsto (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) (𝓝 z.im) (𝓝 (z : ℂ)) :=
    (complexMk_vertical_contDiff z.re).continuous.continuousAt
  exact houter.comp hinner

lemma horizontal_restriction_contDiffAt {f : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    ContDiffAt ℝ 2 (fun x : ℝ => f (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) z.re := by
  have hg : ContDiffAt ℝ 2 (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) z.re :=
    (complexMk_horizontal_contDiff z.im).contDiffAt.of_le (by simp)
  simpa only [Function.comp_def] using! hf.comp z.re hg

lemma vertical_restriction_contDiffAt {f : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    ContDiffAt ℝ 2 (fun y : ℝ => f (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) z.im := by
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) z.im :=
    (complexMk_vertical_contDiff z.re).contDiffAt.of_le (by simp)
  simpa only [Function.comp_def] using! hf.comp z.im hg

/-- The actual coordinate Laplacian is local on the upper half-plane. -/
lemma hyperbolicLaplacian_congr_nhds {f g : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (he : f =ᶠ[𝓝 z] g) : hyperbolicLaplacian f z = hyperbolicLaplacian g z := by
  have hx : horizontalSecond f z = horizontalSecond g z := by
    unfold horizontalSecond
    simpa only [Function.comp_def] using (he.comp_tendsto (horizontal_path_tendsto z)).iteratedDeriv_eq 2
  have hy : verticalSecond f z = verticalSecond g z := by
    unfold verticalSecond
    simpa only [Function.comp_def] using (he.comp_tendsto (vertical_path_tendsto z)).iteratedDeriv_eq 2
  simp only [hyperbolicLaplacian, hx, hy]

@[simp] lemma hyperbolicLaplacian_zero (z : UpperHalfPlane) :
    hyperbolicLaplacian (0 : UpperHalfPlane → ℂ) z = 0 := by
  simp [hyperbolicLaplacian, horizontalSecond, verticalSecond]

/-- Finite-sum linearity of the genuine Laplacian under actual `C²` coordinate regularity. -/
lemma hyperbolicLaplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (z : UpperHalfPlane)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (fun w => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    hyperbolicLaplacian (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, hyperbolicLaplacian (f i) z := by
  unfold hyperbolicLaplacian horizontalSecond verticalSecond
  rw [iteratedDeriv_fun_sum (fun i hi => horizontal_restriction_contDiffAt (hf i hi)),
    iteratedDeriv_fun_sum (fun i hi => vertical_restriction_contDiffAt (hf i hi)),
    ← Finset.sum_add_distrib, Finset.smul_sum]

/-- The actual Poincaré sum commutes with the genuine hyperbolic Laplacian. Local finiteness makes
both sides finite sums in a neighborhood of each point; every coordinate derivative is justified. -/
lemma hyperbolicLaplacian_series {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) :
    hyperbolicLaplacian (series N n φ) z =
      ∑' q : CuspCoset N, hyperbolicLaplacian (term n φ q) z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_term_support hN n φ hb hcut).exists_finset_support z
  have he : series N n φ =ᶠ[𝓝 z] (fun w => ∑ q ∈ s, term n φ q w) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hne
    exact hq (hw hne)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : hyperbolicLaplacian (term n φ q) z = 0 := by
    have hzq : term n φ q =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
      filter_upwards [hs] with w hw
      by_contra hne
      exact hq (hw hne)
    rw [hyperbolicLaplacian_congr_nhds hzq, hyperbolicLaplacian_zero]
  calc
    hyperbolicLaplacian (series N n φ) z = hyperbolicLaplacian (fun w => ∑ q ∈ s, term n φ q w) z :=
      hyperbolicLaplacian_congr_nhds he
    _ = ∑ q ∈ s, hyperbolicLaplacian (term n φ q) z :=
      hyperbolicLaplacian_finset_sum s (term n φ) z (fun q _ =>
        (term_coordinate_contDiffAt n hφ q z.im_pos).of_le (by simp))
    _ = ∑' q : CuspCoset N, hyperbolicLaplacian (term n φ q) z := (tsum_eq_sum hzero).symm

end Erdos287.MaassPoincare
