module

public import Erdos287.KuznetsovRadial.BandSupport
public import Erdos287.SpectralProbe.BandRestriction

/-! Exact compatibility of the actual Fourier Riesz kernels on nested surface bands. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare
open scoped Topology

set_option backward.isDefEq.respectTransparency false

lemma surface_band_projection_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hsubset : Icc (0 : ℝ) T ⊆ Icc 0 U := fun _ hr => ⟨hr.1, hr.2.trans hTU⟩
  have hh := SpectralProbe.surfaceSpectralProjection_mul_of_subset hN
    (Icc 0 T) (Icc 0 U) measurableSet_Icc measurableSet_Icc hsubset
  have hd := congrArg star hh
  simp only [star_mul,
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.star_eq,
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 U) measurableSet_Icc).isSelfAdjoint.star_eq] at hd
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
    hd

lemma bandFourier_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) y =
      bandFourier hN T n u y := by
  have he : bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] bandFourier hN T n u := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [bandFourier_rep hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u),
      bandFourier_rep hN T n u] with t ht hs ht0
    rw [surface_band_projection_nested hN hTU] at ht
    exact (ht ht0).symm.trans (hs ht0)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi
    (bandFourier_contDiff hN U n _).continuousOn (bandFourier_contDiff hN T n u).continuousOn hy

lemma deriv_bandFourier_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) y =
      deriv (bandFourier hN T n u) y := by
  have he : bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᶠ[𝓝 y]
      bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_nested hN hTU n u ht
  exact he.deriv_eq

theorem bandRadialVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN U n y) =
      bandRadialVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialVector hN U n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN U n y)) u =
    inner ℂ (bandRadialVector hN U n y) (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialVector_inner hN U n hy, bandRadialVector_inner hN T n hy,
    bandFourier_nested hN hTU n u hy]

theorem bandRadialDerivativeVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialDerivativeVector hN U n y) =
      bandRadialDerivativeVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialDerivativeVector hN U n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
    (bandRadialDerivativeVector hN U n y)) u = inner ℂ (bandRadialDerivativeVector hN U n y)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialDerivativeVector_inner hN U n hy, bandRadialDerivativeVector_inner hN T n hy,
    deriv_bandFourier_nested hN hTU n u hy]

end

end Erdos287.KuznetsovRadial
