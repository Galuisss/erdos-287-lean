module

public import Erdos287.KuznetsovRadial.BandSupport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A projected genuine Poincaré vector is the Bochner integral of its actual radial Riesz kernel. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open scoped Topology ComplexConjugate

def weightedBandRadial {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (φ : ℝ → ℂ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) :=
  (1 / y ^ 2 : ℝ) • (φ y • bandRadialVector hN T n y)

lemma weightedBandRadial_support {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (φ : ℝ → ℂ)
    {b B : ℝ} (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {y : ℝ} (hy : weightedBandRadial hN T n φ y ≠ 0) : b ≤ y ∧ y ≤ B :=
  hcut y (left_ne_zero_of_smul (right_ne_zero_of_smul hy))

lemma weightedBandRadial_continuous {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : Continuous (weightedBandRadial hN T n φ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hby : b ≤ y
  · have hy : 0 < y := hb.trans_le hby
    have hV : ContinuousAt (bandRadialVector hN T n) y :=
      (bandRadialVector_continuousOn hN T n).continuousAt (isOpen_Ioi.mem_nhds hy)
    have hw : ContinuousAt (fun y : ℝ => 1 / y ^ 2) y :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (ne_of_gt hy))
    exact hw.smul (hφ.continuousAt.smul hV)
  · have hyb : y < b := lt_of_not_ge hby
    have he : weightedBandRadial hN T n φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hyb] with t ht
      have hzero : φ t = 0 := by
        by_contra hne
        exact not_le_of_gt ht (hcut t hne).1
      simp only [weightedBandRadial, hzero, zero_smul, smul_zero, Pi.zero_apply]
    exact continuousAt_const.congr_of_eventuallyEq he

lemma weightedBandRadial_integrable {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : Integrable (weightedBandRadial hN T n φ) := by
  apply (weightedBandRadial_continuous hN T n hφ hb hcut).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
  intro y hy
  by_contra hne
  exact hy (weightedBandRadial_support hN T n φ hcut hne)

theorem band_project_poincare_eq_radial_integral {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), weightedBandRadial hN T n φ y := by
  apply ext_inner_left ℂ
  intro u
  have hE : inner ℂ u (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (poincareL2 hN n hφ hb hcut)) =
      inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) (poincareL2 hN n hφ hb hcut) :=
    ((surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric u _).symm
  rw [hE, surfaceL2_inner_poincare_eq_height]
  have hi := (weightedBandRadial_integrable hN T n hφ hb hcut).integrableOn (s := Ioi (0 : ℝ))
  have hinner := (innerSL ℂ u).integral_comp_comm hi
  change (∫ y in Ioi (0 : ℝ), inner ℂ u (weightedBandRadial hN T n φ y)) =
    inner ℂ u (∫ y in Ioi (0 : ℝ), weightedBandRadial hN T n φ y) at hinner
  rw [← hinner]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (bandFourier_rep hN T n u), ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0]
  have hV : inner ℂ u (bandRadialVector hN T n y) = conj (bandFourier hN T n u y) := by
    rw [← bandRadialVector_inner hN T n hy0 u, inner_conj_symm]
  rw [weightedBandRadial, inner_smul_right_eq_smul, inner_smul_right, hV]

end

end Erdos287.SpectralProbe
