import Erdos287.SpectralProbe.ExchangeBudget.Measurable
import Erdos287.SpectralProbe.ExceptionalNorm
import Erdos287.SpectralProbe.SameSignExceptionalBound

/-! Cauchy--Schwarz for the actual exceptional mass, with the original Fourier columns. -/

namespace Erdos287.SpectralProbe.ExchangeBudget

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def exceptionalPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (exceptionalCoefficientVector hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (sameSignExceptionalProfile hN U g hY) (exceptionalCoefficientVector hN U I b hn0))

theorem norm_exceptionalPairing_sq_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖exceptionalPairing g hY hN U I a b hn0‖ ^ 2 ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) ^ 2 *
        exceptionalSurfaceMass hN U Y I a hn0 * exceptionalSurfaceMass hN U Y I b hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := exceptionalCoefficientVector hN U I a hn0
  let v := exceptionalCoefficientVector hN U I b hn0
  let s := exceptionalHalfGrowthProfile M Y (lt_of_lt_of_le zero_lt_one hY)
  have hs : ∀ r, 0 < s r := fun r => Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hY) _
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (exceptionalCoefficientVector_band hN U hU I b hn0) exceptionalSpectralBand
    measurableSet_exceptionalSpectralBand (surfaceSpectralProjection_idempotent hN _ _ _)
  have hpoint : ∀ᵐ r ∂scalarMeasure M hM v,
      ‖sameSignExceptionalProfile hN U g hY r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) * s r * s r := by
    filter_upwards [hmem] with r hr
    have hh := sameSignExceptionalProfile_upper hN U g hY r hr
    rw [← exceptionalHalfGrowthProfile_sq M Y (lt_of_lt_of_le zero_lt_one hY) r] at hh
    convert hh using 1 <;> dsimp only [s] <;> ring
  have hcs := complexContinuousCalculus_weighted_cauchy M hM
    (sameSignExceptionalProfile hN U g hY) s s hs u v hpoint
  have he (c : ℤ → ℂ) :
      (∫ r, s r ^ 2 ∂scalarMeasure M hM (exceptionalCoefficientVector hN U I c hn0)) =
        exceptionalSurfaceMass hN U Y I c hn0 := by
    rw [← continuousOrbit_norm_sq]
    exact exceptionalGrowthVector_norm_sq hN U hU Y (lt_of_lt_of_le zero_lt_one hY) I c hn0
  simpa only [u, v, he, exceptionalPairing, M, hM] using hcs

theorem norm_exceptionalPairing_le_mass_mean {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖exceptionalPairing g hY hN U I a b hn0‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
        (exceptionalSurfaceMass hN U Y I a hn0 + exceptionalSurfaceMass hN U Y I b hn0) / 2 := by
  let K := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)
  let Ea := exceptionalSurfaceMass hN U Y I a hn0
  let Eb := exceptionalSurfaceMass hN U Y I b hn0
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY)
  have ha : 0 ≤ Ea := exceptionalSurfaceMass_nonneg hN U (by linarith) I a hn0
  have hb : 0 ≤ Eb := exceptionalSurfaceMass_nonneg hN U (by linarith) I b hn0
  have hcs := norm_exceptionalPairing_sq_le g hY hN U hU I a b hn0
  change ‖exceptionalPairing g hY hN U I a b hn0‖ ^ 2 ≤ K ^ 2 * Ea * Eb at hcs
  change ‖exceptionalPairing g hY hN U I a b hn0‖ ≤ K * (Ea + Eb) / 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_nonneg (K * (Ea - Eb))]

lemma continuous_sameSignTransform_exceptional_mellinTwist {Y : ℝ} (g : LogTest Y)
    (hY : 1 ≤ Y) (r : Icc (0 : ℝ) (7 / 64)) :
    Continuous (fun s : ℝ => sameSignTransform (g.mellinTwist s).physical ((r.val : ℂ) * Complex.I)) := by
  have hi (g : LogTest Y) : Integrable (fun u : ℝ =>
      sameSignKernel ((r.val : ℂ) * Complex.I) (Real.exp u) * g.profile u) := by
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using integrable_sameSignKernel_real g hY 0
    · exact integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)
  simp_rw [sameSignTransform_eq_logIntegral]
  apply continuous_of_dominated
    (bound := fun u : ℝ => ‖sameSignKernel ((r.val : ℂ) * Complex.I) (Real.exp u) * g.profile u‖)
  · intro s
    exact (hi (g.mellinTwist s)).aestronglyMeasurable
  · intro s
    apply Eventually.of_forall
    intro u
    simp only [LogTest.mellinTwist, norm_mul, logMellinPhase_norm, one_mul, le_refl]
  · exact (hi g).norm
  · apply Eventually.of_forall
    intro u
    dsimp [LogTest.mellinTwist, logMellinPhase]
    fun_prop

lemma measurable_sameSignExceptionalProfile_mellinTwist {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Measurable (fun s : ℝ => sameSignExceptionalProfile hN U (g.mellinTwist s) hY) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro r
  exact ((continuous_sameSignTransform_exceptional_mellinTwist g hY
    (clippedExceptionalParameter (bandLaplacian hN U) r)).div_const _).measurable

lemma continuous_exceptionalCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℝ → ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n)) :
    Continuous (fun s => exceptionalCoefficientVector hN U I (a s) hn0) := by
  unfold exceptionalCoefficientVector subbandCoefficientVector bandCoefficientVector
  apply (surfaceSpectralProjection hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand).continuous.comp
  exact continuous_finsetSum _ (fun n _ =>
    ((Complex.continuous_conj.comp (ha n n.property)).smul continuous_const))

lemma stronglyMeasurable_exceptionalPairing_mellinTwist {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℝ → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n))
    (hb : ∀ n ∈ I, Continuous (fun s => b s n)) :
    StronglyMeasurable (fun s => exceptionalPairing (g.mellinTwist s) hY hN U I (a s) (b s) hn0) := by
  have hp := (measurable_sameSignExceptionalProfile_mellinTwist hN U g hY).stronglyMeasurable
  have hc := (continuous_complexContinuousCalculus (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U)).comp_stronglyMeasurable hp
  have hv := (continuous_exceptionalCoefficientVector hN U I a hn0 ha).stronglyMeasurable
  have hw := (continuous_exceptionalCoefficientVector hN U I b hn0 hb).stronglyMeasurable
  exact hv.inner ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hc.prodMk hw))

end
end Erdos287.SpectralProbe.ExchangeBudget
