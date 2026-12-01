import Erdos287.KuznetsovRadial.SameSignHankelPairing

/-! Actual native J₀ Hankel Plancherel for the compact physical DI sources. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def hankelEnergyIntegrand {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (r : ℝ) : ℂ :=
  (r : ℂ) * (hankelSourceTransform g r * conj (hankelSourceTransform h r))

lemma hankelEnergy_fourier_weight {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) (r : ℝ) :
    (r : ℂ) * ((𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r *
      conj ((𝓕 (radialHankelSchwartz h hZ) : SchwartzMap ℂ ℂ) r)) =
      (2 * Real.pi : ℂ) * hankelEnergyIntegrand g h (2 * Real.pi * r) := by
  rw [radialHankelSchwartz_fourier_real, radialHankelSchwartz_fourier_real]
  simp only [hankelEnergyIntegrand, map_mul, map_ofNat, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

theorem integrable_hankelEnergyIntegrand {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) : Integrable (hankelEnergyIntegrand g h) := by
  let F := 𝓕 (radialHankelSchwartz g hY)
  let G := 𝓕 (radialHankelSchwartz h hZ)
  have hi := (integrable_realAxisSchwartz_mul (schwartzProductConj F G)).const_mul
    ((2 * Real.pi : ℂ)⁻¹)
  have he : (fun r : ℝ => (2 * Real.pi : ℂ)⁻¹ * ((r : ℂ) * schwartzProductConj F G r)) =
      fun r : ℝ => hankelEnergyIntegrand g h (2 * Real.pi * r) := by
    funext r
    rw [schwartzProductConj_apply, hankelEnergy_fourier_weight g h hY hZ]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]
  rw [he] at hi
  exact (integrable_comp_mul_left_iff (hankelEnergyIntegrand g h)
    (by positivity : 2 * Real.pi ≠ 0)).mp hi

theorem hankelSourceTransform_parseval {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    (∫ r : ℝ in Ioi 0, g.physical r * conj (h.physical r) / (r : ℂ)) =
      ∫ r : ℝ in Ioi 0, hankelEnergyIntegrand g h r := by
  have hh := radialSchwartzPair_plancherel (radialHankelSchwartz g hY) (radialHankelSchwartz h hZ)
    (fun z => (radialHankelSchwartz_norm g hY z).symm)
    (fun z => (radialHankelSchwartz_norm h hZ z).symm)
    (radialHankelSchwartz_fourier_norm g hY) (radialHankelSchwartz_fourier_norm h hZ)
  have hs : (∫ r : ℝ in Ioi 0, (r : ℂ) *
      (radialHankelSchwartz g hY r * conj (radialHankelSchwartz h hZ r))) =
      ∫ r : ℝ in Ioi 0, g.physical r * conj (h.physical r) / (r : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [radialHankelSchwartz_real g hY hr.le, radialHankelSchwartz_real h hZ hr.le,
      map_div₀, Complex.conj_ofReal]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [hs] at hh
  rw [hh]
  simp_rw [hankelEnergy_fourier_weight g h hY hZ]
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 (by positivity : 0 < 2 * Real.pi),
    mul_zero, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_inv_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]

end

end Erdos287.KuznetsovRadial
