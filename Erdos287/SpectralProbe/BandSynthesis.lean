module

public import Erdos287.SpectralProbe.BandPairing
public import Erdos287.SpectralProbe.ComplexSynthesis

/-! The projected finite actual Poincaré probe in its genuine radial integral representation. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound

theorem band_project_combination_eq_radial_integral {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (combinationL2 hN I a φ hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), ∑ n ∈ I, a n • weightedBandRadial hN T n (φ n) y := by
  rw [combinationL2_eq_sum]
  rw [map_sum]
  simp_rw [map_smul, band_project_poincare_eq_radial_integral]
  rw [Finset.sum_coe_sort I (fun n => a n • ∫ y in Ioi (0 : ℝ), weightedBandRadial hN T n (φ n) y)]
  have hsum := integral_finsetSum I (fun n hn =>
    ((weightedBandRadial_integrable hN T n (hφ n hn) hb (hcut n hn)).integrableOn
      (s := Ioi (0 : ℝ))).smul (a n))
  simp only [Pi.smul_apply] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_smul]

theorem band_project_scaledCombination_eq_radial_integral {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (g : ℝ → ℂ) (hg : Continuous g) {P l U : ℝ}
    (hP : 0 < P) (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP) =
        ∫ y in Ioi (0 : ℝ), ∑ n ∈ I, a n • weightedBandRadial hN T n (scaledProfile g n) y := by
  exact band_project_combination_eq_radial_integral hN T I a (scaledProfile g)
    (fun n _ => sqrtProfile_continuous hg _) (div_pos hl (mul_pos (by norm_num) hP))
      (scaledProfile_heightSupport I hl hP hcut hn0 hnP)

end

end Erdos287.SpectralProbe
