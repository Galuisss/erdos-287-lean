import Erdos287.BesselConnection.ProbeAverage
import Erdos287.SpectralProbe.Chirped

/-! The high-frequency lower bound in the original physical `ds/s` coordinates. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform
open scoped Topology

/-- The actual smooth multiplicative phase used in the high-frequency test vector. -/
def highChirpedProbe (tstar s : ℝ) : ℂ :=
  (probeR (1000 * s) : ℂ) * ((1000 * s : ℝ) : ℂ) ^ ((tstar : ℂ) * Complex.I)

/-- Agreement with the actual smooth chirped probe used by the quotient L² vector. -/
theorem highChirpedProbe_eq (tstar : ℝ) :
    highChirpedProbe tstar = chirpedProbe tstar (1 / 1000) := by
  funext s
  have he : s / (1 / 1000 : ℝ) = 1000 * s := by ring
  by_cases hs : 0 < s
  · have hz : ((1000 * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [highChirpedProbe, chirpedProbe, scaledProbe, probe, he, multiplicativePhase]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 1000 * s)]
    congr 1
    ring
  · have hz : probeR (1000 * s) = 0 := by
      by_contra hn
      have h := (probeR_support hn).1
      nlinarith
    simp only [highChirpedProbe, chirpedProbe, scaledProbe, probe, he, hz,
      Complex.ofReal_zero, zero_mul]

/-- The genuine physical K average, with its standard logarithmic measure. -/
def highPhysicalAverage (t tstar : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), highChirpedProbe tstar s * K ((t : ℂ) * Complex.I) (2 * Real.pi * s) / (s : ℂ)

/-- Exact scaling and exponential substitution identify the physical and logarithmic averages. -/
theorem highPhysicalAverage_eq (t tstar : ℝ) :
    highPhysicalAverage t tstar = highFrequencyAverage t tstar := by
  let F : ℝ → ℂ := fun s =>
    highChirpedProbe tstar s * K ((t : ℂ) * Complex.I) (2 * Real.pi * s) / (s : ℂ)
  let G : ℝ → ℂ := fun y =>
    (probeR y : ℂ) * (y : ℂ) ^ ((tstar : ℂ) * Complex.I) *
      K ((t : ℂ) * Complex.I) (2 * Real.pi / 1000 * y) / (y : ℂ)
  have hs := integral_comp_mul_left_Ioi' F 0 (by norm_num : (0 : ℝ) < 1 / 1000)
  simp only [mul_zero] at hs
  change (1 / 1000 : ℝ) • (∫ y in Ioi (0 : ℝ), F (1 / 1000 * y)) = highPhysicalAverage t tstar at hs
  have hscale : highPhysicalAverage t tstar = ∫ y in Ioi (0 : ℝ), G y := by
    rw [← hs, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    have he : (1000 : ℝ) * (1 / 1000 * y) = y := by ring
    have ha : 2 * Real.pi * (1 / 1000 * y) = 2 * Real.pi / 1000 * y := by ring
    simp only [F, G, highChirpedProbe, he, ha, Algebra.smul_def]
    change ((1 / 1000 : ℝ) : ℂ) * _ = _
    push_cast
    field_simp
  rw [hscale, ← integral_comp_exp]
  have hwhole : (∫ v : ℝ, Real.exp v • G (Real.exp v)) =
      ∫ v : ℝ, (logProbe v : ℂ) * logPhase tstar v *
        K ((t : ℂ) * Complex.I) (highArgument v) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    simp only [G, Algebra.smul_def, cpow_exp_imag, logProbe, highArgument]
    change (Real.exp v : ℂ) * _ = _
    field_simp
  rw [hwhole]
  change _ = ∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase tstar v *
    K ((t : ℂ) * Complex.I) (highArgument v)
  rw [← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
  intro v hv
  have hz : logProbe v = 0 := by
    by_contra h
    apply hv.2
    apply logRaw_support
    intro hr
    apply h
    change logRaw v / mass = 0
    rw [hr, zero_div]
  rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]

/-- The actual high-frequency physical probe has the required Gamma lower bound. -/
theorem highPhysicalAverage_lower {t tstar : ℝ} (ht : 10 ≤ t) (hmatch : |tstar - t| ≤ 1 / 2) :
    (3 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤ ‖highPhysicalAverage t tstar‖ := by
  rw [highPhysicalAverage_eq]
  exact highFrequencyAverage_lower ht hmatch

end
end Erdos287.SpectralProbe
