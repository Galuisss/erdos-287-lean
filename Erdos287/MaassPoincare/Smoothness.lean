module

public import Erdos287.MaassPoincare.Gram
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups ContDiff Topology

noncomputable section

/-- The seed in the genuine real coordinates of the complex upper half-plane. -/
def coordinateSeed (n : ℤ) (φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  φ w.im * Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (w.re : ℂ))

lemma coordinateSeed_contDiff (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (coordinateSeed n φ) := by
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hre : ContDiff ℝ ∞ (fun w : ℂ => (w.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have hexp : ContDiff ℝ ∞ (fun w : ℂ =>
      Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (w.re : ℂ))) :=
    (contDiff_const.mul hre).cexp
  exact (hφ.comp him).mul hexp

/-- The actual complex fractional-linear expression of an integral determinant-one matrix. -/
def complexAction (g : SL(2, ℤ)) (w : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))

lemma complexAction_denom_ne_zero (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    (g 1 0 : ℂ) * w + (g 1 1 : ℂ) ≠ 0 := by
  have hh := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) ⟨w, hw⟩
  change (((g 1 0 : ℤ) : ℝ) : ℂ) * w + (((g 1 1 : ℤ) : ℝ) : ℂ) ≠ 0 at hh
  simpa only [Complex.ofReal_intCast] using hh

lemma complexAction_contDiffAt (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (complexAction g) w := by
  have hh : ContDiffAt ℂ ∞ (complexAction g) w := by
    unfold complexAction
    fun_prop (disch := exact complexAction_denom_ne_zero g hw)
  exact hh.restrict_scalars ℝ

lemma seed_action_coordinate (n : ℤ) (φ : ℝ → ℂ) (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    seed n φ (g • UpperHalfPlane.ofComplex w) = coordinateSeed n φ (complexAction g w) := by
  change coordinateSeed n φ ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ) = _
  congr 1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

lemma seed_action_contDiffAt (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (fun z => seed n φ (g • UpperHalfPlane.ofComplex z)) w := by
  have hs := (coordinateSeed_contDiff n hφ).contDiffAt.comp w (complexAction_contDiffAt g hw)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with z hz
  exact seed_action_coordinate n φ g hz

lemma term_coordinate_contDiffAt {N : ℕ} (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (q : CuspCoset N) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (fun z => term n φ q (UpperHalfPlane.ofComplex z)) w := by
  induction q using Quotient.inductionOn with | h g =>
    exact seed_action_contDiffAt n hφ g.val hw

/-- Every smooth positive-height seed gives a genuinely smooth automorphic Poincaré function in the
actual real upper-half-plane coordinates. Local finiteness closes all derivative interchanges. -/
lemma series_coordinate_contDiffAt {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (fun z => series N n φ (UpperHalfPlane.ofComplex z)) w := by
  have hlocal := locallyFinite_term_support hN n φ hb hcut
  obtain ⟨s, hs⟩ := finsum_eventually_eq_sum hlocal (UpperHalfPlane.ofComplex w)
  have hseries : ∀ᶠ z in 𝓝 (UpperHalfPlane.ofComplex w),
      series N n φ z = ∑ q ∈ s, term n φ q z := by
    filter_upwards [hs] with z hz
    rw [show series N n φ z = ∑ᶠ q : CuspCoset N, term n φ q z from
      tsum_eq_finsum (term_hasFiniteSupport hN n φ hb hcut z)]
    exact hz
  have hcont : ContinuousAt UpperHalfPlane.ofComplex w :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hw).continuousAt
  have he := hcont.eventually hseries
  have hfinite : ContDiffAt ℝ ∞
      (fun z => ∑ q ∈ s, term n φ q (UpperHalfPlane.ofComplex z)) w :=
    ContDiffAt.sum (fun q _ => term_coordinate_contDiffAt n hφ q hw)
  exact hfinite.congr_of_eventuallyEq he

lemma series_coordinate_contDiffOn {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) :
    ContDiffOn ℝ ∞ (fun z => series N n φ (UpperHalfPlane.ofComplex z)) {w : ℂ | 0 < w.im} :=
  fun _ hw => (series_coordinate_contDiffAt hN n hφ hb hcut hw).contDiffWithinAt

lemma compact_series_coordinate_contDiffOn {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ContDiffOn ℝ ∞ (fun z => series N n compactSeed (UpperHalfPlane.ofComplex z)) {w : ℂ | 0 < w.im} :=
  series_coordinate_contDiffOn hN n compactSeed_contDiff (by norm_num : (0 : ℝ) < 3 / 2)
    (fun _ hy => (compactSeed_support hy).1)

end

end Erdos287.MaassPoincare
