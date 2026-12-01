import Erdos287.KuznetsovRadial.CauchyFactorization

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

/-- The actual bounded first-moment surface Laplacian on a finite nonnegative PVM band. -/
def bandLaplacian {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  surfaceBorelCalculus hN (spectralBandMoment T)

lemma bandLaplacian_isSelfAdjoint {N : ℕ} (hN : 0 < N) (T : ℝ) : IsSelfAdjoint (bandLaplacian hN T) :=
  boundedBorelCalculus_isSelfAdjoint _ _ _

/-- The genuine physical frequency of a nonzero width-one Fourier mode. -/
def bandFourierFrequency (n : ℤ) : ℝ := 2 * Real.pi * (n.natAbs : ℝ)

lemma bandFourierFrequency_pos {n : ℤ} (hn : n ≠ 0) : 0 < bandFourierFrequency n := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  unfold bandFourierFrequency
  positivity

lemma bandFourierFrequency_sq (n : ℤ) : (2 * Real.pi * (n : ℝ)) ^ 2 = bandFourierFrequency n ^ 2 := by
  simp only [bandFourierFrequency, mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The concrete actual Hilbert-space Fourier coefficient vector obtained from the genuine
finite-band radial K Cauchy data at physical argument `1/8`. -/
def bandRadialCoefficient {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    Lp ℂ 2 (quotientArea N) :=
  radialCoefficient (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (bandFourierFrequency n) (bandFourierFrequency_pos hn)
    (bandRadialVector hN T n (radialBaseHeight (bandFourierFrequency n)))
    (bandRadialDerivativeVector hN T n (radialBaseHeight (bandFourierFrequency n)))

/-- The true surface finite-band radial Riesz kernel factors through the native physical K
functional calculus and its concrete actual Hilbert-space coefficient vector. -/
theorem bandRadialVector_K_factorization {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    bandRadialVector hN T n y =
      physicalKOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandFourierFrequency n) y (bandRadialCoefficient hN T n hn) ∧
    bandRadialDerivativeVector hN T n y =
      physicalKFirstOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandFourierFrequency n) y (bandRadialCoefficient hN T n hn) := by
  have hV (y : ℝ) (hy : 0 < y) : HasDerivAt (bandRadialVector hN T n)
      (bandRadialDerivativeVector hN T n y) y := bandRadialVector_hasDerivAt hN T n hy
  have hVp (y : ℝ) (hy : 0 < y) :
      HasDerivAt (bandRadialDerivativeVector hN T n)
        (bandFourierFrequency n ^ 2 • bandRadialVector hN T n y -
          (1 / y ^ 2 : ℝ) • bandLaplacian hN T (bandRadialVector hN T n y)) y := by
    simpa only [bandFourierFrequency_sq n, bandLaplacian] using
      bandRadialDerivativeVector_hasDerivAt hN T n hy
  have hpoly : ∀ᶠ y : ℝ in atTop,
      ‖bandRadialVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y ∧
      ‖bandRadialDerivativeVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact bandRadialVectors_linear_growth hN T n hy
  exact eq_physicalKOperator_of_linear_growth (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (bandFourierFrequency_pos hn) hV hVp (by unfold bandRadialGrowthConstant; positivity) hpoly y hy

lemma bandLaplacian_commute_projection {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (bandLaplacian hN T) (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc) := by
  have hEP : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc * bandLaplacian hN T =
      bandLaplacian hN T := by
    apply ContinuousLinearMap.ext
    intro u
    exact surface_band_firstMoment_projection hN T u
  have hPE := congrArg star hEP
  simp only [star_mul, (bandLaplacian_isSelfAdjoint hN T).star_eq,
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.star_eq] at hPE
  rw [commute_iff_eq]
  exact hPE.trans hEP.symm

lemma radialCoefficient_fixed_of_commuting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (P : H →L[ℂ] H) (hMP : Commute M P) {a : ℝ} (ha : 0 < a)
    (u v : H) (hu : P u = u) (hv : P v = v) :
    P (radialCoefficient M hM a ha u v) = radialCoefficient M hM a ha u v := by
  have hcomm (f : C(spectrum ℝ M, ℝ)) (w : H) :
      P (cfcHom (R := ℝ) hM f w) = cfcHom (R := ℝ) hM f (P w) :=
    congrArg (fun S : H →L[ℂ] H => S w) (hM.commute_cfcHom hM hMP f).eq.symm
  unfold radialCoefficient physicalKOperator physicalKFirstOperator
  rw [hcomm, map_add, hcomm, hcomm, hu, hv]

/-- The genuine finite-band Fourier coefficient vector itself belongs to its actual surface PVM
band, so all subsequent scalar spectral measures come from the same true surface spectrum. -/
theorem bandRadialCoefficient_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialCoefficient hN T n hn) =
      bandRadialCoefficient hN T n hn := by
  exact radialCoefficient_fixed_of_commuting _ _ _ (bandLaplacian_commute_projection hN T)
    (bandFourierFrequency_pos hn) _ _
    (bandRadialVector_projection hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn)))
    (bandRadialDerivativeVector_projection hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn)))

/-- The genuine measurable Fourier coefficient of every actual finite-band vector is the native
K radial functional calculus paired with the concrete actual coefficient vector. -/
theorem surface_band_fourier_eq_K_pairing {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    (u : Lp ℂ 2 (quotientArea N)) :
    heightFourierCoefficient
      (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      fun y => inner ℂ
        (physicalKOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (bandFourierFrequency n) y (bandRadialCoefficient hN T n hn)) u := by
  filter_upwards [ae_restrict_of_ae (bandFourier_rep hN T n u), ae_restrict_mem measurableSet_Ioi]
    with y hy hy0
  rw [hy hy0, ← bandRadialVector_inner hN T n hy0, (bandRadialVector_K_factorization hN T n hn hy0).1]

end Erdos287.KuznetsovRadial
