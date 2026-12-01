import Erdos287.ClassicalDI.IntervalMean.Basic
import Erdos287.ClassicalDI.Selberg.FixedSieve
import Erdos287.SpectralProbe.BandIntegral

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false

theorem exceptionalBand_subset_window {T : ℝ} (hT : 1 / 4 ≤ T) :
    IntervalMean.exceptionalBand ⊆ Icc (0 : ℝ) T := by
  intro r hr
  have hh := IntervalMean.exceptionalBand_subset hr
  exact ⟨hh.1, hh.2.trans hT⟩

theorem surfaceMass_at_band {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 1 / 4 ≤ T) (Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ r in IntervalMean.exceptionalBand, Y ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN T I (fun n => star (a n)) hn0)) =
      IntervalMean.surfaceMass hN Y I a hn0 := by
  unfold IntervalMean.surfaceMass
  rw [← bandCoefficientVector_surfaceMeasure_restrict hN hT I
    (fun n => star (a n)) hn0 IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand IntervalMean.exceptionalBand_subset]

theorem fixed_surface_mass_bound {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    IntervalMean.surfaceMass hN (max 1 ((N : ℝ) / P)) I a hn0 ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let μ := surfaceSpectralMeasure hN
    (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)
  let w : ℝ → ℝ :=
    fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
  have hw : Continuous w := by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hi : IntegrableOn w Selberg.exceptionalSpectralBand μ :=
    hw.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : IntervalMean.exceptionalBand ⊆ Selberg.exceptionalSpectralBand :=
    fun _ hr => ⟨hr.1, hr.2.le⟩
  have hmono := setIntegral_mono_set hi
    (Filter.Eventually.of_forall (fun r => Real.rpow_nonneg
      (zero_le_one.trans (le_max_left _ _)) _))
    (Filter.Eventually.of_forall hsub)
  change (∫ r in IntervalMean.exceptionalBand, w r ∂μ) ≤ _ at hmono ⊢
  exact hmono.trans (Selberg.fixed_exceptional_surface_large_sieve hN I a hP hn0 hnP)

theorem spectral_growth_mass_eq {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hT : 1 / 4 ≤ T) {Y : ℝ} (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ r, exceptionalGrowthProfile (bandLaplacian hN T) Y hY r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T IntervalMean.exceptionalBand
          IntervalMean.measurableSet_exceptionalBand I a hn0)) =
      IntervalMean.surfaceMass hN Y I a hn0 := by
  have hw : Continuous (fun r : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - r))) :=
    (Real.continuous_const_rpow hY.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  exact (integral_band_scalarMeasure_projection hN T (bandLaplacian_isSelfAdjoint hN T)
    IntervalMean.exceptionalBand IntervalMean.measurableSet_exceptionalBand
    (exceptionalBand_subset_window hT)
    (bandCoefficientVector hN T I (fun n => star (a n)) hn0) _
    hw.stronglyMeasurable).trans (surfaceMass_at_band hN hT Y I a hn0)

theorem fixed_spectral_mass_bound {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalWeightProfile (bandLaplacian hN T) N P r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T IntervalMean.exceptionalBand
          IntervalMean.measurableSet_exceptionalBand I a hn0)) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hm := spectral_growth_mass_eq hN T hT
    (zero_lt_one.trans_le (le_max_left 1 ((N : ℝ) / P))) I a hn0
  change (∫ r, exceptionalWeightProfile (bandLaplacian hN T) N P r
    ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (subbandCoefficientVector hN T IntervalMean.exceptionalBand
        IntervalMean.measurableSet_exceptionalBand I a hn0)) =
    IntervalMean.surfaceMass hN (max 1 ((N : ℝ) / P)) I a hn0 at hm
  rw [hm]
  exact fixed_surface_mass_bound hN I a hP hn0 hnP

end

end Erdos287.ClassicalDI.CorrectedBound
