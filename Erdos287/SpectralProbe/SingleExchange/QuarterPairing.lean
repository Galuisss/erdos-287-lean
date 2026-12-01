import Erdos287.SpectralProbe.SingleExchange.Partition
import Erdos287.SpectralProbe.ExchangeBudget.Pointwise

/-! The shared threshold atom is paid for two actual Fourier columns. -/

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

lemma quarter_profile_integral_bound {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖sameSignRegularProfile hN U g hY r‖ ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (quarterCoefficientVector hN U I a hn0)) ≤
        Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / N) * coefficientMass I a := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := quarterCoefficientVector hN U I a hn0
  let f := sameSignRegularProfile hN U g hY
  have hzband := surfaceSubband_fixed_band hN U ({1 / 4} : Set ℝ) (measurableSet_singleton _)
    (quarter_subset_window hU) (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM z hzband {1 / 4}
    (measurableSet_singleton _) (surfaceSpectralProjection_idempotent hN _ _ _)
  have hp (r : spectrum ℝ M) (hr : r.val ∈ ({1 / 4} : Set ℝ)) : ‖f r‖ = ‖sameSignTransform g.physical 0‖ := by
    have he : r.val = 1 / 4 := mem_singleton_iff.mp hr
    change ‖sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ)‖ = _
    rw [he, sub_self, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, Real.cosh_zero,
      Complex.ofReal_one, div_one]
  have hi : (∫ r, ‖f r‖ ∂scalarMeasure M hM z) = ‖sameSignTransform g.physical 0‖ *
      (surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)).real {1 / 4} := by
    calc
      _ = ∫ r, ‖sameSignTransform g.physical 0‖ ∂scalarMeasure M hM z :=
        integral_congr_ae (hmem.mono (fun r hr => hp r hr))
      _ = _ := by
        have hh := integral_band_scalarMeasure_projection hN U hM ({1 / 4} : Set ℝ)
          (measurableSet_singleton _) (quarter_subset_window hU)
          (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
          (fun _ : ℝ => ‖sameSignTransform g.physical 0‖) stronglyMeasurable_const
        change (∫ r, ‖sameSignTransform g.physical 0‖ ∂scalarMeasure M hM z) = _ at hh
        rw [hh]
        simp only [setIntegral_const, smul_eq_mul, Measure.real]
        ring
  have hd : ‖sameSignTransform g.physical 0‖ ≤ Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g := by
    simpa only [Complex.ofReal_zero, abs_zero, add_zero, one_pow, div_one] using sameSignTransform_real_upper g hY (t := 0)
  have hm := quarter_atom_mass_bound hN U hU I a hP hn0 hnP
  rw [hi]
  have hh := mul_le_mul hd hm (ENNReal.toReal_nonneg) (diRegularBudget_nonneg g hY)
  convert hh using 1
  rw [show Real.exp 301200 = Real.exp 200 * Real.exp 301000 by rw [← Real.exp_add]; norm_num]
  unfold coefficientMass
  ring

theorem norm_quarterBilinearPairing_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    {P A : ℝ} (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hA : 0 ≤ A)
    (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖quarterBilinearPairing g hY hN U I a b hn0‖ ≤
      Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / N) * A := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hD := derivativeBudget_nonneg g
  have h₁ := quarter_profile_integral_bound g hY hN U hU I a hP hn0 hnP
  have h₂ := quarter_profile_integral_bound g hY hN U hU I b hP hn0 hnP
  rw [ha] at h₁
  rw [hb] at h₂
  have hcs := complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (sameSignRegularProfile hN U g hY) (quarterCoefficientVector hN U I a hn0) (quarterCoefficientVector hN U I b hn0)
  have hh := mul_le_mul h₁ h₂ (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact hcs.trans (by simpa only [pow_two] using hh)

lemma continuous_quarterCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℝ → ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n)) :
    Continuous (fun s => quarterCoefficientVector hN U I (a s) hn0) := by
  unfold quarterCoefficientVector subbandCoefficientVector bandCoefficientVector
  apply (surfaceSpectralProjection hN {1 / 4} (measurableSet_singleton _)).continuous.comp
  exact continuous_finsetSum _ (fun n _ =>
    ((Complex.continuous_conj.comp (ha n n.property)).smul continuous_const))

lemma stronglyMeasurable_quarterBilinearPairing_mellinTwist {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℝ → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n))
    (hb : ∀ n ∈ I, Continuous (fun s => b s n)) :
    StronglyMeasurable (fun s => quarterBilinearPairing (g.mellinTwist s) hY hN U I (a s) (b s) hn0) := by
  have hp := (measurable_sameSignRegularProfile_mellinTwist hN U g hY).stronglyMeasurable
  have hc := (continuous_complexContinuousCalculus (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U)).comp_stronglyMeasurable hp
  have hv := (continuous_quarterCoefficientVector hN U I a hn0 ha).stronglyMeasurable
  have hw := (continuous_quarterCoefficientVector hN U I b hn0 hb).stronglyMeasurable
  exact hv.inner ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hc.prodMk hw))

end
end Erdos287.SpectralProbe.SingleExchange
