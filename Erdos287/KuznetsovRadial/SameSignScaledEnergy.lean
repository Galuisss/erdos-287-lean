import Erdos287.KuznetsovRadial.SameSignScaledHeatFourier
import Erdos287.KuznetsovRadial.SameSignSchwartzConvolution

/-! Actual Sears–Titchmarsh energy against a compact test at arbitrary positive physical dilation. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def highDilatedHankelEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a : ℝ) : ℂ :=
  ∫ q : ℝ in Ioi 1, (q : ℂ) * (hankelSourceTransform g q * conj (dilatedHankelSource h a q))

lemma schwartzHeatVector_physicalCosineDerivative {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    schwartzHeatVector (physicalCosineDerivativeSchwartz g hY) = cosineHeatDerivative g := by
  funext u
  rw [schwartzHeatVector, physicalCosineDerivativeSchwartz_apply]
  rfl

theorem highDilatedHankelEnergy_eq_fourierPair {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = -(1 / Real.pi ^ 2 : ℂ) * ∫ w : ℝ,
      (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a
          (lt_of_lt_of_le zero_lt_one ha))) w) := by
  let F := physicalCosineDerivativeSchwartz g hY
  let G := dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a (lt_of_lt_of_le zero_lt_one ha)
  have hh : highDilatedHankelEnergy g h a = (4 / Real.pi ^ 2 : ℂ) * ∫ q : ℝ in Ioi 1,
      (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    dsimp only [highDilatedHankelEnergy]
    rw [hankelSourceTransform_abelKernel g hY hq, dilatedHankelSource_abel_inverse h hZ ha hq,
      map_mul]
    have hc : conj (-(2 / Real.pi : ℂ)) = -(2 / Real.pi : ℂ) := by
      simp only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
    rw [hc]
    change _ = (4 / Real.pi ^ 2 : ℂ) * ((q : ℂ) *
      ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) * conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)))
    ring
  rw [hh, schwartzAbelEnergy_eq_fourierPair]
  change _ = -(1 / Real.pi ^ 2 : ℂ) * ∫ w : ℝ,
    (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) * conj (𝓕 (schwartzHeatVector G) w)
  have he : schwartzHeatVector F = cosineHeatDerivative g := schwartzHeatVector_physicalCosineDerivative g hY
  rw [he]
  ring

def sameSignDilatedFourierEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a w : ℝ) : ℂ :=
  ((w ^ 2 : ℝ) : ℂ) * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w *
    sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) ((Real.pi * w : ℝ) : ℂ))

theorem highDilatedHankelEnergy_eq_fourierEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (-4 : ℂ) * ∫ w : ℝ, sameSignDilatedFourierEnergyDensity g h a w := by
  rw [highDilatedHankelEnergy_eq_fourierPair g h (lt_of_lt_of_le zero_lt_one hY) hZ ha]
  have he : (fun w : ℝ =>
      (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a
          (lt_of_lt_of_le zero_lt_one ha))) w)) =ᵐ[volume]
      fun w : ℝ => (4 * Real.pi ^ 2 : ℂ) * sameSignDilatedFourierEnergyDensity g h a w := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with w hw
    rw [cosineHeatDerivative_fourier g hY, dilatedHeatDerivative_fourier h hZ ha hw]
    simp only [sameSignDilatedFourierEnergyDensity, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_pow]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [integral_congr_ae he, integral_const_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

def sameSignDilatedEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ) *
    conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))

lemma sameSignDilatedFourierEnergyDensity_scaled {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a w : ℝ) :
    sameSignDilatedFourierEnergyDensity g h a w =
      -(1 / (2 * Real.pi) : ℂ) * sameSignDilatedEnergyDensity g h a (Real.pi * w) := by
  by_cases hw : w = 0
  · subst w
    simp only [sameSignDilatedFourierEnergyDensity, sameSignDilatedEnergyDensity,
      zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, zero_mul, mul_zero, Real.tanh_zero]
  · rw [sameSignDilatedFourierEnergyDensity, fourier_logTanhKernel hw, sameSignDilatedEnergyDensity,
      show Real.pi * (Real.pi * w) = Real.pi ^ 2 * w by ring]
    push_cast
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> ring

/-- Exact full-line native Sears energy against an actual physically dilated compact test. -/
theorem highDilatedHankelEnergy_eq_sears_full {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (2 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ, sameSignDilatedEnergyDensity g h a t := by
  rw [highDilatedHankelEnergy_eq_fourierEnergy g h hY hZ ha]
  simp_rw [sameSignDilatedFourierEnergyDensity_scaled g h a]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr Real.pi_pos), Complex.real_smul]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
