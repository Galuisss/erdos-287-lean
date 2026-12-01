module

public import Erdos287.MaassPoincare.SmoothDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff Topology

lemma coordinateDerivative_congr_nhds {f h : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (he : f =ᶠ[𝓝 z] h) : coordinateDerivative f z = coordinateDerivative h z := by
  have hc : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have ht := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
    change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at ht
    simpa only [UpperHalfPlane.ofComplex_apply] using ht
  unfold coordinateDerivative
  exact (he.comp_tendsto hc).fderiv_eq

@[simp] lemma coordinateDerivative_zero (z : UpperHalfPlane) :
    coordinateDerivative (0 : UpperHalfPlane → ℂ) z = 0 := by
  simp [coordinateDerivative]

lemma coordinateDerivative_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (z : UpperHalfPlane)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun w => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    coordinateDerivative (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, coordinateDerivative (f i) z := by
  exact fderiv_fun_sum hf

/-- Full first-derivative interchange for the actual locally finite Poincaré series. -/
lemma coordinateDerivative_series {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) :
    coordinateDerivative (series N n φ) z =
      ∑' q : CuspCoset N, coordinateDerivative (term n φ q) z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_term_support hN n φ hb hcut).exists_finset_support z
  have he : series N n φ =ᶠ[𝓝 z] (fun w => ∑ q ∈ s, term n φ q w) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (hw hn)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : coordinateDerivative (term n φ q) z = 0 := by
    have hzq : term n φ q =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
      filter_upwards [hs] with w hw
      by_contra hn
      exact hq (hw hn)
    rw [coordinateDerivative_congr_nhds hzq, coordinateDerivative_zero]
  rw [coordinateDerivative_congr_nhds he]
  rw [coordinateDerivative_finset_sum s (term n φ) z
    (fun q _ => (term_coordinate_contDiffAt n hφ q z.im_pos).differentiableAt (by simp))]
  exact (tsum_eq_sum hzero).symm

lemma dirichletDensity_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun w => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    dirichletDensity (fun w => ∑ i ∈ s, f i w) F z = ∑ i ∈ s, dirichletDensity (f i) F z := by
  unfold dirichletDensity
  rw [coordinateDerivative_finset_sum s f z hf]
  simp only [sum_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]

/-- The actual intrinsic energy density of a Poincaré function is its full coset sum; all first
coordinate derivatives and sums are interchanged using actual local finiteness. -/
lemma dirichletDensity_series {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (series N n φ) F z =
      ∑' q : CuspCoset N, dirichletDensity (term n φ q) F z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_term_support hN n φ hb hcut).exists_finset_support z
  have he : series N n φ =ᶠ[𝓝 z] (fun w => ∑ q ∈ s, term n φ q w) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (hw hn)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : dirichletDensity (term n φ q) F z = 0 := by
    have hzq : term n φ q =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
      filter_upwards [hs] with w hw
      by_contra hn
      exact hq (hw hn)
    simp only [dirichletDensity, coordinateDerivative_congr_nhds hzq, coordinateDerivative_zero,
      zero_apply, zero_mul, zero_add, smul_zero]
  have hder := coordinateDerivative_congr_nhds he
  calc
    dirichletDensity (series N n φ) F z = dirichletDensity (fun w => ∑ q ∈ s, term n φ q w) F z := by
      simp only [dirichletDensity, hder]
    _ = ∑ q ∈ s, dirichletDensity (term n φ q) F z :=
      dirichletDensity_finset_sum s (term n φ) F z
        (fun q _ => (term_coordinate_contDiffAt n hφ q z.im_pos).differentiableAt (by simp))
    _ = ∑' q : CuspCoset N, dirichletDensity (term n φ q) F z := (tsum_eq_sum hzero).symm

end Erdos287.MaassPoincare
