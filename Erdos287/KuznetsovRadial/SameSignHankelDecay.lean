import Erdos287.KuznetsovRadial.SameSignAbelCoordinates
import Erdos287.KuznetsovRadial.SameSignHankelInversion

/-! Actual Schwartz decay and joint absolute convergence for the iterated Abel source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def hankelFourthBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  (2 * Real.pi) ^ 3 * (SchwartzMap.seminorm ℂ 4 0) (𝓕 (radialHankelSchwartz g hY))

lemma hankelFourthBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    0 ≤ hankelFourthBudget g hY := by
  unfold hankelFourthBudget
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

theorem hankelSourceTransform_fourth_bound {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {r : ℝ} (hr : 0 < r) : r ^ 4 * ‖hankelSourceTransform g r‖ ≤ hankelFourthBudget g hY := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have he := radialHankelSchwartz_fourier_real g hY (r / c)
  rw [show 2 * Real.pi * (r / c) = r by dsimp [c]; field_simp] at he
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 (radialHankelSchwartz g hY)) 4 ((r / c : ℝ) : ℂ)
  rw [he, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hc)] at hs
  change (r / c) ^ 4 * (c * ‖hankelSourceTransform g r‖) ≤ _ at hs
  calc
    _ = c ^ 3 * ((r / c) ^ 4 * (c * ‖hankelSourceTransform g r‖)) := by field_simp <;> ring
    _ ≤ c ^ 3 * (SchwartzMap.seminorm ℂ 4 0) (𝓕 (radialHankelSchwartz g hY)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := rfl

def doubleHankelAbelRow {Y : ℝ} (g : LogTest Y) (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + p.1 ^ 2 + p.2 ^ 2))

lemma norm_doubleHankelAbelRow_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ}
    (hq : 1 ≤ q) (p : ℝ × ℝ) :
    ‖doubleHankelAbelRow g q p‖ ≤
      hankelFourthBudget g hY / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) := by
  let r := Real.sqrt (q ^ 2 + p.1 ^ 2 + p.2 ^ 2)
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hrs : r ^ 2 = q ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hbase : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 := by nlinarith
  have hprod : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 ^ 2), sq_nonneg (p.2 ^ 2),
      mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]
  have hpow : (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤ r ^ 4 := by
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ 1 + p.1 ^ 2 + p.2 ^ 2) (sq_nonneg r)).mpr hbase
    simpa only [← pow_mul] using hh
  apply (le_div_iff₀ (by positivity : 0 < (1 + p.1 ^ 2) * (1 + p.2 ^ 2))).mpr
  change ‖hankelSourceTransform g r‖ * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤ _
  calc
    _ ≤ ‖hankelSourceTransform g r‖ * r ^ 4 := mul_le_mul_of_nonneg_left (hprod.trans hpow) (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hankelSourceTransform_fourth_bound g hY hr

/-- The actual twice-Abel source is jointly absolutely integrable on the full real plane. -/
theorem integrable_doubleHankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (doubleHankelAbelRow g q) (volume.prod volume) := by
  have hc : Continuous (doubleHankelAbelRow g q) :=
    (continuous_hankelSourceTransform g hY).comp (by fun_prop)
  apply ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (hankelFourthBudget g hY)).mono'
    hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    norm_doubleHankelAbelRow_le g hY hq p

end

end Erdos287.KuznetsovRadial
