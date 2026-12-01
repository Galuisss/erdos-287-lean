import Erdos287.ClassicalDI.Bessel.Continuity
import Erdos287.ClassicalDI.Bessel.OppositeQuarter
import Erdos287.ClassicalDI.Selberg.FixedSieve
import Erdos287.SpectralProbe.SameSignRegularBound
import Erdos287.SpectralProbe.OppositeExceptionalProfile
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def clippedExceptionalParameter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) : C(spectrum ℝ R, Icc (0 : ℝ) (1 / 4)) :=
  ⟨fun r => ⟨min (1 / 4) (Real.sqrt (1 / 4 - r.val)),
    ⟨le_min (by norm_num) (Real.sqrt_nonneg _), min_le_left _ _⟩⟩, by fun_prop⟩

def sameSignExceptionalProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  ⟨fun r => sameSignTransform g.physical
      (((clippedExceptionalParameter (bandLaplacian hN T) r).val : ℂ) * Complex.I) /
    (Real.cos (Real.pi * (clippedExceptionalParameter (bandLaplacian hN T) r).val) : ℂ),
    ((Bessel.continuous_sameSignTransform_exceptional g hY).comp
      (clippedExceptionalParameter (bandLaplacian hN T)).continuous).div (by fun_prop)
        (fun r => Complex.ofReal_ne_zero.mpr (ne_of_gt
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
            (Bessel.exceptional_cos_half
              (clippedExceptionalParameter (bandLaplacian hN T) r).property.1
              (clippedExceptionalParameter (bandLaplacian hN T) r).property.2))))⟩

theorem sameSignExceptionalProfile_apply {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ∈ Selberg.exceptionalSpectralBand) :
    sameSignExceptionalProfile hN T g hY r =
      sameSignTransform g.physical ((Real.sqrt (1 / 4 - r.val) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) := by
  simp only [sameSignExceptionalProfile, ContinuousMap.coe_mk, clippedExceptionalParameter,
    min_eq_right (Selberg.exceptionalSpectralBand_parameter hr).2]

theorem sameSignExceptionalProfile_upper {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ∈ Selberg.exceptionalSpectralBand) :
    ‖sameSignExceptionalProfile hN T g hY r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := Selberg.exceptionalSpectralBand_parameter hr
  have hc := Bessel.exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖sameSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := sameSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero,
        one_pow, div_one, Real.rpow_zero, mul_one] using hh
    · exact Bessel.sameSignTransform_exceptional_upper g hY
        (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [sameSignExceptionalProfile_apply hN T g hY r hr, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

def completeSameSignProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  SpectralProbe.sameSignRegularProfile hN T g hY +
    sameSignExceptionalProfile hN T g hY -
      ContinuousMap.const _ (sameSignTransform g.physical 0)

theorem completeSameSignProfile_regular {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : 1 / 4 ≤ r.val) :
    completeSameSignProfile hN T g hY r =
      SpectralProbe.sameSignRegularProfile hN T g hY r := by
  have he : Real.sqrt (1 / 4 - r.val) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hp : sameSignExceptionalProfile hN T g hY r =
      sameSignTransform g.physical 0 := by
    change sameSignTransform g.physical
      (((min (1 / 4 : ℝ) (Real.sqrt (1 / 4 - r.val)) : ℝ) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * min (1 / 4) (Real.sqrt (1 / 4 - r.val))) : ℂ) = _
    rw [he]
    norm_num
  change SpectralProbe.sameSignRegularProfile hN T g hY r +
    sameSignExceptionalProfile hN T g hY r - sameSignTransform g.physical 0 = _
  rw [hp, add_sub_cancel_right]

theorem completeSameSignProfile_exceptional {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ≤ 1 / 4) :
    completeSameSignProfile hN T g hY r = sameSignExceptionalProfile hN T g hY r := by
  have he : Real.sqrt (r.val - 1 / 4) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hp : SpectralProbe.sameSignRegularProfile hN T g hY r =
      sameSignTransform g.physical 0 := by
    change sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) = _
    rw [he]
    simp
  change SpectralProbe.sameSignRegularProfile hN T g hY r +
    sameSignExceptionalProfile hN T g hY r - sameSignTransform g.physical 0 = _
  rw [hp]
  ring

theorem completeSameSignProfile_eq_native {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ∈ Icc (3 / 16) T) :
    completeSameSignProfile hN T g hY r = sameSignPositiveMultiplier g r.val := by
  by_cases hreg : 1 / 4 ≤ r.val
  · rw [completeSameSignProfile_regular hN T g hY r hreg,
      sameSignPositiveMultiplier, ite_eq_left hreg]
    rfl
  · have he : r.val ∈ Selberg.exceptionalSpectralBand :=
      ⟨hr.1, (lt_of_not_ge hreg).le⟩
    rw [completeSameSignProfile_exceptional hN T g hY r he.2,
      sameSignExceptionalProfile_apply hN T g hY r he,
      sameSignPositiveMultiplier, ite_eq_right hreg]

theorem oppositeRegularProfile_exceptional_upper {N : ℕ} (hN : 0 < N) (T : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN T)) (hr : r.val ∈ Selberg.exceptionalSpectralBand) :
    ‖oppositeRegularProfile hN T g r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := Selberg.exceptionalSpectralBand_parameter hr
  have hc := Bessel.exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖oppositeSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := oppositeSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero,
        one_pow, div_one, Real.rpow_zero, mul_one] using hh
    · exact Bessel.oppositeSignTransform_exceptional_upper g hY
        (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [SpectralProbe.oppositeRegularProfile_exceptional_apply hN T g (by linarith)
    r hr.2 hc0.ne', norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

end

end Erdos287.ClassicalDI.CorrectedBound
