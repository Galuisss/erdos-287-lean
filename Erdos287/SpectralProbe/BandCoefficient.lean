import Erdos287.KuznetsovRadial.ScaledAverage
import Erdos287.SpectralProbe.BandSynthesis

/-! The finite genuine radial Fourier coefficient vector and its actual projected probe identity. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

def bandCoefficientVector {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  ∑ n : I, a n • bandRadialCoefficient hN T n (hn0 n n.property)

lemma bandCoefficientVector_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandCoefficientVector hN T I a hn0) =
      bandCoefficientVector hN T I a hn0 := by
  simp only [bandCoefficientVector, map_sum, map_smul, bandRadialCoefficient_projection]

theorem band_project_scaledCombination_eq_native_calculus {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (g : ℝ → ℂ) (hg : Continuous g) {P l U : ℝ}
    (hP : 0 < P) (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP) =
        complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) g)
          (bandCoefficientVector hN T I a hn0) := by
  have hcont : ∀ n ∈ I, Continuous (scaledProfile g n) := fun n _ => sqrtProfile_continuous hg _
  have hheight := scaledProfile_heightSupport I hl hP hcut hn0 hnP
  have hb : 0 < l / (2 * P) := div_pos hl (mul_pos (by norm_num) hP)
  have heq := combinationL2_eq_sum hN I a (scaledProfile g) hcont hb hheight
  change scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP = _ at heq
  rw [heq, map_sum]
  simp_rw [map_smul]
  unfold bandCoefficientVector
  rw [map_sum]
  simp_rw [map_smul]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  exact band_project_scaledPoincare_eq_native_calculus hN T n (hn0 n n.property) hg hl hcut hb
    (hheight n n.property)

end

end Erdos287.SpectralProbe
