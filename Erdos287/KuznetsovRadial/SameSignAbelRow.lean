import Erdos287.KuznetsovRadial.SameSignPhysicalFourier

/-! The genuine physical cosine source is the actual Abel row of its Hankel transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

lemma positive_scale_complex_norm {c : ℝ} (hc : 0 < c) (q t : ℝ) :
    c * ‖((q / c : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (q ^ 2 + (c * t) ^ 2) := by
  have hn : ‖((q / c : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt ((q / c) ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  rw [hn]
  calc
    _ = Real.sqrt (c ^ 2) * Real.sqrt ((q / c) ^ 2 + t ^ 2) := by rw [Real.sqrt_sq hc.le]
    _ = Real.sqrt (c ^ 2 * ((q / c) ^ 2 + t ^ 2)) := (Real.sqrt_mul (sq_nonneg c) _).symm
    _ = _ := by congr 1; field_simp <;> ring

def hankelAbelRow {Y : ℝ} (g : LogTest Y) (q t : ℝ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + t ^ 2))

lemma radialSource_fourier_scaled_row {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q t : ℝ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ)
      (((q / (2 * Real.pi) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((2 * Real.pi : ℝ) : ℂ) * hankelAbelRow g q (2 * Real.pi * t) := by
  rw [radialHankelSchwartz_fourier, positive_scale_complex_norm (by positivity : 0 < 2 * Real.pi)]
  rfl

theorem integrable_hankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    Integrable (hankelAbelRow g q) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hline := (integrable_schwartz_horizontal_slice (𝓕 (radialHankelSchwartz g hY)) (q / c)).const_mul
    ((c : ℂ)⁻¹)
  have hs : Integrable (fun t : ℝ => hankelAbelRow g q (c * t)) := by
    apply hline.congr
    apply Eventually.of_forall
    intro t
    dsimp only [c]
    rw [radialSource_fourier_scaled_row]
    field_simp
  have hh := hs.comp_mul_left' (inv_ne_zero hc)
  apply hh.congr
  exact Eventually.of_forall (fun t => by
    dsimp only [Function.comp_apply]
    rw [mul_inv_cancel_left₀ hc])

/-- Exact source Fourier slice: the cosine source equals half the full transverse Hankel row. -/
theorem physicalCosineSource_eq_hankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    2 * physicalCosineSource g q = ∫ t : ℝ, hankelAbelRow g q t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have haxis : 𝓕 (realAxisSchwartz (radialHankelSchwartz g hY) : ℝ → ℂ) (q / c) =
      2 * physicalCosineSource g q := by
    have hh := realAxis_radialSource_fourier g hY (q / c)
    rw [SchwartzMap.fourier_coe] at hh
    rw [show 2 * Real.pi * (q / c) = q by dsimp [c]; field_simp] at hh
    exact hh
  calc
    _ = schwartzComplexMarginal (𝓕 (radialHankelSchwartz g hY)) (q / c) := by
      rw [schwartzComplexMarginal_fourier_slice, haxis]
    _ = ∫ t : ℝ, (c : ℂ) * hankelAbelRow g q (c * t) := by
      unfold schwartzComplexMarginal
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => radialSource_fourier_scaled_row g hY q t)
    _ = _ := by
      rw [integral_const_mul]
      have hh : (∫ t : ℝ, hankelAbelRow g q t) = c • ∫ t : ℝ, hankelAbelRow g q (c * t) := by
        rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
          mul_inv_cancel₀ hc.ne', one_smul]
      rw [Complex.real_smul] at hh
      exact hh.symm

lemma hankelAbelRow_neg {Y : ℝ} (g : LogTest Y) (q t : ℝ) :
    hankelAbelRow g q (-t) = hankelAbelRow g q t := by simp only [hankelAbelRow, neg_sq]

/-- The usual positive Abel row, with every convergence condition supplied by the actual source. -/
theorem physicalCosineSource_eq_positive_hankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    physicalCosineSource g q = ∫ t : ℝ in Ioi 0, hankelAbelRow g q t := by
  have hi := integrable_hankelAbelRow g hY q
  have hn : (∫ t : ℝ in Ioi 0, hankelAbelRow g q (-t)) = ∫ t : ℝ in Iic 0, hankelAbelRow g q t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (hankelAbelRow g q)
  simp only [hankelAbelRow_neg] at hn
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← hn, ← physicalCosineSource_eq_hankelAbelRow g hY q] at hh
  linear_combination -hh / 2

end

end Erdos287.KuznetsovRadial
