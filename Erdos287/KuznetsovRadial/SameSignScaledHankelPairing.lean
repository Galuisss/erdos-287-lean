import Erdos287.KuznetsovRadial.SameSignScaledRadial

/-! Genuine Hankel Plancherel pairings against compact tests at arbitrary positive physical dilation. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma continuous_dilatedPhysical {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) :
    Continuous (dilatedPhysical g a) :=
  (logTest_physical_contDiff g hY).continuous.comp (continuous_id.div_const a)

theorem integrable_dilatedPhysical {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ} (ha : 0 < a) :
    Integrable (dilatedPhysical g a) := by
  have hi := ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
    (logTest_physical_hasCompactSupport g hY)).comp_mul_left' (inv_ne_zero ha.ne')
  change Integrable (fun x : ℝ => g.physical (x / a))
  simpa only [div_eq_mul_inv, mul_comm] using hi

def dilatedHankelEnergyIntegrand {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a r : ℝ) : ℂ :=
  (r : ℂ) * (hankelSourceTransform g r * conj (dilatedHankelSource h a r))

lemma dilatedHankelEnergy_fourier_weight {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (r : ℂ) * ((𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r *
      conj ((𝓕 (dilatedRadialSchwartz h hZ a ha) : SchwartzMap ℂ ℂ) r)) =
      (2 * Real.pi : ℂ) * dilatedHankelEnergyIntegrand g h a (2 * Real.pi * r) := by
  rw [radialHankelSchwartz_fourier_real, dilatedRadialSchwartz_fourier_real h hZ ha]
  simp only [dilatedHankelEnergyIntegrand, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem integrable_dilatedHankelEnergyIntegrand {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) : Integrable (dilatedHankelEnergyIntegrand g h a) := by
  let F := 𝓕 (radialHankelSchwartz g hY)
  let G := 𝓕 (dilatedRadialSchwartz h hZ a ha)
  have hi := (integrable_realAxisSchwartz_mul (schwartzProductConj F G)).const_mul ((2 * Real.pi : ℂ)⁻¹)
  have he : (fun r : ℝ => (2 * Real.pi : ℂ)⁻¹ * ((r : ℂ) * schwartzProductConj F G r)) =
      fun r : ℝ => dilatedHankelEnergyIntegrand g h a (2 * Real.pi * r) := by
    funext r
    rw [schwartzProductConj_apply, dilatedHankelEnergy_fourier_weight g h hY hZ ha]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]
  rw [he] at hi
  exact (integrable_comp_mul_left_iff (dilatedHankelEnergyIntegrand g h a)
    (by positivity : 2 * Real.pi ≠ 0)).mp hi

theorem hankelSourceTransform_dilated_parseval {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    (∫ r : ℝ in Ioi 0, g.physical r * conj (dilatedPhysical h a r) / (r : ℂ)) =
      ∫ r : ℝ in Ioi 0, dilatedHankelEnergyIntegrand g h a r := by
  have hh := radialSchwartzPair_plancherel (radialHankelSchwartz g hY) (dilatedRadialSchwartz h hZ a ha)
    (fun z => (radialHankelSchwartz_norm g hY z).symm) (dilatedRadialSchwartz_norm h hZ a ha)
    (radialHankelSchwartz_fourier_norm g hY)
    (radialSchwartz_fourier_norm _ (dilatedRadialSchwartz_norm h hZ a ha))
  have hs : (∫ r : ℝ in Ioi 0, (r : ℂ) *
      (radialHankelSchwartz g hY r * conj (dilatedRadialSchwartz h hZ a ha r))) =
      ∫ r : ℝ in Ioi 0, g.physical r * conj (dilatedPhysical h a r) / (r : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [radialHankelSchwartz_real g hY hr.le, dilatedRadialSchwartz_real h hZ a ha hr.le,
      map_div₀, Complex.conj_ofReal]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [hs] at hh
  rw [hh]
  simp_rw [dilatedHankelEnergy_fourier_weight g h hY hZ ha]
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 (by positivity : 0 < 2 * Real.pi),
    mul_zero, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_inv_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]

end

end Erdos287.KuznetsovRadial
