import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.Atoms
import Erdos287.KuznetsovRadial.BandFactorization
import Erdos287.KuznetsovRadial.BandResolution
import Erdos287.SpectralProbe.BandMeasure

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap KuznetsovRadial SpectralResolution Filter
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma band_projection_zero_commute {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc)
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)) := by
  rw [commute_iff_eq, ← surfaceSpectralProjection_inter, ← surfaceSpectralProjection_inter]
  simp only [inter_comm]

lemma bandFourier_zeroAtom_eq_zero {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) y = 0 := by
  have hcomm := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
    (band_projection_zero_commute hN T).eq
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) =
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hcomm
  have hg := surfaceSpectralProjection_singleton_graph hN 0
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
  change (_, (0 : ℂ) • _) ∈ _ at hg
  rw [zero_smul] at hg
  rw [← hcomm] at hg
  have hzero := surface_zero_eigengraph_fourier_eq_zero hN _ hg hn
  have hae : bandFourier hN T n
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [ae_restrict_of_ae (bandFourier_rep hN T n
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u)),
      ae_restrict_of_ae hzero, ae_restrict_mem measurableSet_Ioi] with t ht hz htpos
    exact (ht htpos).symm.trans (hz htpos)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi (bandFourier_contDiff hN T n _).continuousOn
    continuousOn_const hy

lemma deriv_bandFourier_zeroAtom_eq_zero {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u)) y = 0 := by
  have he : bandFourier hN T n
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) =ᶠ[𝓝 y] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_zeroAtom_eq_zero hN T hn u ht
  exact he.deriv_eq.trans (hasDerivAt_const y (0 : ℂ)).deriv

lemma zero_projection_bandRadialVector {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandRadialVector hN T n y) = 0 := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN {0} (measurableSet_singleton 0)).isSelfAdjoint.isSymmetric
    (bandRadialVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (bandRadialVector hN T n y)) u = inner ℂ (bandRadialVector hN T n y)
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) at hh
  rw [hh, inner_zero_left, bandRadialVector_inner hN T n hy, bandFourier_zeroAtom_eq_zero hN T hn u hy]

lemma zero_projection_bandRadialDerivativeVector {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandRadialDerivativeVector hN T n y) = 0 := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN {0} (measurableSet_singleton 0)).isSelfAdjoint.isSymmetric
    (bandRadialDerivativeVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (bandRadialDerivativeVector hN T n y)) u = inner ℂ (bandRadialDerivativeVector hN T n y)
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) at hh
  rw [hh, inner_zero_left, bandRadialDerivativeVector_inner hN T n hy,
    deriv_bandFourier_zeroAtom_eq_zero hN T hn u hy]

lemma bandLaplacian_zero_projection_commute {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (bandLaplacian hN T) (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)) := by
  rw [commute_iff_eq, bandLaplacian, ← surfaceBorelCalculus_indicator,
    ← surfaceBorelCalculus_mul, ← surfaceBorelCalculus_mul]
  apply surfaceBorelCalculus_congr hN
  intro t
  exact mul_comm _ _

lemma radialCoefficient_annihilated_of_commuting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (P : H →L[ℂ] H) (hMP : Commute M P) {a : ℝ} (ha : 0 < a)
    (u v : H) (hu : P u = 0) (hv : P v = 0) :
    P (radialCoefficient M hM a ha u v) = 0 := by
  have hcomm (f : C(spectrum ℝ M, ℝ)) (w : H) :
      P (cfcHom (R := ℝ) hM f w) = cfcHom (R := ℝ) hM f (P w) :=
    congrArg (fun A : H →L[ℂ] H => A w) (hM.commute_cfcHom hM hMP f).eq.symm
  unfold radialCoefficient physicalKOperator physicalKFirstOperator
  rw [hcomm, map_add, hcomm, hcomm, hu, hv, map_zero, map_zero, add_zero, map_zero]

/-- The actual normalized Fourier--K radial coefficient vector has no zero-eigenvalue atom. -/
theorem zero_projection_bandRadialCoefficient {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandRadialCoefficient hN T n hn) = 0 := by
  unfold bandRadialCoefficient
  exact radialCoefficient_annihilated_of_commuting
    (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (surfaceSpectralProjection hN {0} (measurableSet_singleton 0))
    (bandLaplacian_zero_projection_commute hN T) (bandFourierFrequency_pos hn) _ _
    (zero_projection_bandRadialVector hN T hn (radialBaseHeight_pos (bandFourierFrequency_pos hn)))
    (zero_projection_bandRadialDerivativeVector hN T hn (radialBaseHeight_pos (bandFourierFrequency_pos hn)))

/-- The original scalar surface PVM of the true radial coefficient has zero mass at zero. -/
theorem bandRadialCoefficient_zero_spectral_mass {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn) {0} = 0 := by
  have hi := surfaceSpectralProjection_inner hN {0} (measurableSet_singleton 0)
    (bandRadialCoefficient hN T n hn)
  rw [zero_projection_bandRadialCoefficient, inner_zero_right] at hi
  have hreal : (surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)).real {0} = 0 :=
    Complex.ofReal_injective hi.symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal

/-- The bounded-band scalar measure of the true radial coefficient has zero endpoint mass. -/
theorem bandRadialCoefficient_zero_realScalarMeasure {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn) {0} = 0 := by
  have he : realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn) = surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn) :=
    SpectralProbe.surface_band_realScalarMeasure hN T _
      (bandRadialCoefficient_projection hN T n hn) (bandLaplacian_isSelfAdjoint hN T)
  exact (congrArg (fun μ : Measure ℝ => μ {0}) he).trans
    (bandRadialCoefficient_zero_spectral_mass hN T n hn)

end

end Erdos287.TauCetiPort.Smooth
