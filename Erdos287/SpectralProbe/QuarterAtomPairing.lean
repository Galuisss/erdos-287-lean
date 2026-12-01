import Erdos287.SpectralProbe.QuarterAtomBudget
import Erdos287.SpectralProbe.SameSignRegularBound

/-! The exact common threshold pairing is an explicitly paid regular spectral error. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

def quarterCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN U {1 / 4} (measurableSet_singleton _) I a hn0

lemma quarter_subset_window {U : ℝ} (hU : 1 / 4 ≤ U) : ({1 / 4} : Set ℝ) ⊆ Icc 0 U := by
  intro x hx
  rw [mem_singleton_iff] at hx
  subst x
  exact ⟨by norm_num, hU⟩

def quarterSameSignPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (quarterCoefficientVector hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (sameSignRegularProfile hN U g hY) (quarterCoefficientVector hN U I a hn0))

lemma norm_quarterSameSignPairing_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖quarterSameSignPairing g hY hN U I a hn0‖ ≤ ‖sameSignTransform g.physical 0‖ *
      (surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)).real {1 / 4} := by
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
  have hcs := complexContinuousCalculus_cauchy_schwarz M hM f z z
  have hn : 0 ≤ ∫ r, ‖f r‖ ∂scalarMeasure M hM z := integral_nonneg (fun _ => norm_nonneg _)
  have hh := (sq_le_sq₀ (norm_nonneg (inner ℂ z (complexContinuousCalculus M hM f z))) hn).mp
    (by simpa only [pow_two] using hcs)
  exact hh.trans_eq hi

/-- The endpoint shared by the two closed spectral windows has the ordinary fixed-level budget. -/
theorem quarterSameSignPairing_bound {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖quarterSameSignPairing g hY hN U I a hn0‖ ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) *
      derivativeBudget g * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hd : ‖sameSignTransform g.physical 0‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g := by
    simpa only [Complex.ofReal_zero, abs_zero, add_zero, one_pow, div_one] using
      (sameSignTransform_real_upper g hY (t := 0))
  have hm := quarter_atom_mass_bound hN U hU I a hP hn0 hnP
  apply (norm_quarterSameSignPairing_le g hY hN U hU I a hn0).trans
  have hh := mul_le_mul hd hm
    (show 0 ≤ (surfaceSpectralMeasure hN
      (bandCoefficientVector hN U I (fun n => star (a n)) hn0)).real {1 / 4} by exact ENNReal.toReal_nonneg)
    (diRegularBudget_nonneg g hY)
  convert hh using 1
  rw [show Real.exp 301200 = Real.exp 200 * Real.exp 301000 by rw [← Real.exp_add]; norm_num]
  ring

end
end Erdos287.SpectralProbe
