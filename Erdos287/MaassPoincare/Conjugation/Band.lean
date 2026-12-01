import Erdos287.MaassPoincare.Conjugation.Spectral
import Erdos287.KuznetsovRadial.BandFactorization
import Erdos287.MaassPoincare.Conjugation.RadialCalculus

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory Set Filter KuznetsovRadial
open scoped ComplexConjugate ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma continuous_eq_of_height_tests {c d : ℝ → ℂ}
    (hc : ContinuousOn c (Ioi 0)) (hd : ContinuousOn d (Ioi 0))
    (hTest : ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → ∀ {b B : ℝ}, 0 < b →
      (∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B) → (∫ y, χ y • c y) = ∫ y, χ y • d y) :
    EqOn c d (Ioi 0) := by
  have hzero : ∀ᵐ y, 0 < y → c y - d y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.sub hd).locallyIntegrableOn measurableSet_Ioi)
    intro χ hχ hχc hχs
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨b, hb, hmin⟩ := hχc.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨B, hB, hmax⟩ := hχc.exists_isMaxOn hne continuous_id.continuousOn
      have hb0 : 0 < b := hχs hb
      have hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B :=
        fun y hy => ⟨hmin (subset_tsupport χ hy), hmax (subset_tsupport χ hy)⟩
      have hi := integrable_positive_test_smul (hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hb0 hcut
      have hj := integrable_positive_test_smul (hd.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hb0 hcut
      change (∫ y, χ y • (c y - d y)) = 0
      simp_rw [smul_sub]
      rw [integral_sub hi hj, hTest χ hχ hb0 hcut, sub_self]
    · have hχ0 : χ = 0 := by
        ext y
        by_contra hn
        exact hne ⟨y, subset_tsupport χ hn⟩
      simp [hχ0]
  have hae : c =ᵐ[volume.restrict (Ioi (0 : ℝ))] d := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hzero] with y hy hy0
    exact sub_eq_zero.mp (hy hy0)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hc hd

lemma heightTest_conj (χ : ℝ → ℝ) : (fun y => conj (heightTest χ y)) = heightTest χ := by
  funext y
  simp [heightTest]

lemma bandFourier_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T (-n) (conjugate u) y = conj (bandFourier hN T n u y) := by
  apply continuous_eq_of_height_tests
    (bandFourier_contDiff hN T (-n) (conjugate u)).continuousOn
    (Complex.continuous_conj.comp_continuousOn (bandFourier_contDiff hN T n u).continuousOn) ?_ hy
  intro χ hχ b B hb hcut
  have hp : poincareL2 hN (-n) (heightTest_continuous hχ.continuous) hb (heightTest_support χ hcut) =
      conjugate (poincareL2 hN n (heightTest_continuous hχ.continuous) hb (heightTest_support χ hcut)) := by
    apply Lp.ext
    filter_upwards [(memLp_seriesOnSurface hN (-n) (heightTest_continuous hχ.continuous) hb
      (heightTest_support χ hcut)).coeFn_toLp,
      conjugate_ae (poincareL2 hN n (heightTest_continuous hχ.continuous) hb (heightTest_support χ hcut)),
      (memLp_seriesOnSurface hN n (heightTest_continuous hχ.continuous) hb
        (heightTest_support χ hcut)).coeFn_toLp] with q hA hB hC
    have hs := seriesOnSurface_conj N n (heightTest χ) q
    rw [heightTest_conj] at hs
    exact hA.trans (hs.trans (hB.trans (congrArg conj hC)).symm)
  rw [integral_test_fourier_rep hN _ (-n) (bandFourier_rep hN T (-n) (conjugate u))
    hχ.continuous hb hcut, surfaceSpectralProjection_conjugate, hp, conjugate_inner,
    Complex.conj_conj]
  calc
    _ = conj (∫ y, χ y • bandFourier hN T n u y) := by
      rw [integral_test_fourier_rep hN _ n (bandFourier_rep hN T n u) hχ.continuous hb hcut,
        Complex.conj_conj]
    _ = _ := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with t
      simp [Complex.real_smul]

lemma deriv_bandFourier_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T (-n) (conjugate u)) y = conj (deriv (bandFourier hN T n u) y) := by
  have he : bandFourier hN T (-n) (conjugate u) =ᶠ[𝓝 y]
      (fun t => conj (bandFourier hN T n u t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_conjugate hN T n u ht
  rw [he.deriv_eq]
  exact deriv.star

lemma bandRadialVector_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    bandRadialVector hN T (-n) y = conjugate (bandRadialVector hN T n y) := by
  apply ext_inner_right ℂ
  intro u
  rw [bandRadialVector_inner hN T (-n) hy, conjugate_inner_left,
    bandRadialVector_inner hN T n hy]
  simpa only [conjugate_conjugate] using bandFourier_conjugate hN T n (conjugate u) hy

lemma bandRadialDerivativeVector_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    bandRadialDerivativeVector hN T (-n) y = conjugate (bandRadialDerivativeVector hN T n y) := by
  apply ext_inner_right ℂ
  intro u
  rw [bandRadialDerivativeVector_inner hN T (-n) hy, conjugate_inner_left,
    bandRadialDerivativeVector_inner hN T n hy]
  simpa only [conjugate_conjugate] using deriv_bandFourier_conjugate hN T n (conjugate u) hy

lemma bandLaplacian_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    bandLaplacian hN T (conjugate u) = conjugate (bandLaplacian hN T u) :=
  surfaceBorelCalculus_conjugate hN _ u

lemma band_cfcHom_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ)
    (f : C(spectrum ℝ (bandLaplacian hN T), ℝ)) (u : Lp ℂ 2 (quotientArea N)) :
    cfcHom (bandLaplacian_isSelfAdjoint hN T) f (conjugate u) =
      conjugate (cfcHom (bandLaplacian_isSelfAdjoint hN T) f u) :=
  cfcHom_realLinear _ _ realOperator (bandLaplacian_conjugate hN T) f u

/-- The actual normalized radial Fourier vector at negative frequency is its pointwise conjugate. -/
lemma bandRadialCoefficient_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    bandRadialCoefficient hN T (-n) (neg_ne_zero.mpr hn) =
      conjugate (bandRadialCoefficient hN T n hn) := by
  have hf : bandFourierFrequency (-n) = bandFourierFrequency n := by
    simp [bandFourierFrequency]
  unfold bandRadialCoefficient
  simp only [hf]
  rw [bandRadialVector_conjugate hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn)),
    bandRadialDerivativeVector_conjugate hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn))]
  exact radialCoefficient_realLinear _ _ realOperator (bandLaplacian_conjugate hN T) _ _ _

end

end Erdos287.MaassPoincare.Conjugation
