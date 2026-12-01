import Erdos287.KernelParameters
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Concrete one-dimensional integrals for the rectangular sieve kernel. -/

namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

/-- The profile before the simplex cutoff and smoothing. -/
def g (y : ℝ) : ℝ := 1 / (1 + y)

def mass (k : ℝ) : ℝ := 1 - 1 / k

lemma continuousOn_g {k : ℝ} (_hk : 1 ≤ k) : ContinuousOn g (Icc 0 (k - 1)) := by
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro y hy
  change 1 + y ≠ 0
  linarith [hy.1]

lemma integrable_g {k : ℝ} (hk : 1 ≤ k) :
    IntervalIntegrable g volume 0 (k - 1) :=
  (continuousOn_g hk).intervalIntegrable_of_Icc (by linarith)

lemma integrable_g_sq {k : ℝ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun y ↦ g y ^ 2) volume 0 (k - 1) :=
  ((continuousOn_g hk).pow 2).intervalIntegrable_of_Icc (by linarith)

theorem integral_g {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, g y) = Real.log k := by
  unfold g
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ 1 / x) 1]
  simpa using integral_one_div_of_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < k)

theorem integral_g_sq {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, g y ^ 2) = mass k := by
  have hint := integrable_g_sq hk
  have hderiv : ∀ y ∈ uIcc 0 (k - 1),
      HasDerivAt (fun y : ℝ ↦ -(1 / (1 + y))) (g y ^ 2) y := by
    intro y hy
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ k - 1)] at hy
    have hne : 1 + y ≠ 0 := by linarith [hy.1]
    convert (((hasDerivAt_id y).const_add 1).inv hne).neg using 1
    · funext x
      simp
    · simp [g]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [mass]
  ring

theorem integral_y_mul_g_sq {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, y * g y ^ 2) = Real.log k - mass k := by
  have heq : ∀ y ∈ uIcc 0 (k - 1), y * g y ^ 2 = g y - g y ^ 2 := by
    intro y hy
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ k - 1)] at hy
    have hne : 1 + y ≠ 0 := by linarith [hy.1]
    dsimp [g]
    field_simp
    ring
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_sub (integrable_g hk) (integrable_g_sq hk),
    integral_g hk, integral_g_sq hk]

theorem integral_y_sq_mul_g_sq {k : ℝ} (hk : 1 ≤ k) :
    (∫ y in 0..k - 1, y ^ 2 * g y ^ 2) = k - 1 / k - 2 * Real.log k := by
  have heq : ∀ y ∈ uIcc 0 (k - 1),
      y ^ 2 * g y ^ 2 = 1 - 2 * g y + g y ^ 2 := by
    intro y hy
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ k - 1)] at hy
    have hne : 1 + y ≠ 0 := by linarith [hy.1]
    dsimp [g]
    field_simp
    ring
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add
      ((intervalIntegrable_const).sub ((integrable_g hk).const_mul 2))
      (integrable_g_sq hk),
    intervalIntegral.integral_sub intervalIntegrable_const ((integrable_g hk).const_mul 2),
    intervalIntegral.integral_const_mul, integral_g hk, integral_g_sq hk]
  simp [mass]
  ring

lemma mass_pos {k : ℝ} (hk : 1 < k) : 0 < mass k := by
  dsimp [mass]
  have : 1 / k < 1 := (div_lt_one (by linarith)).mpr hk
  linarith

/-- The normalized square density on the interval `[0,k-1]`. -/
def density (k y : ℝ) : ℝ := g y ^ 2 / mass k

theorem integral_density {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, density k y) = 1 := by
  simp only [density, intervalIntegral.integral_div, integral_g_sq hk.le]
  exact div_self (ne_of_gt (mass_pos hk))

theorem mean_density {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, y * density k y) = Real.log k / mass k - 1 := by
  simp_rw [density, ← mul_div_assoc]
  rw [intervalIntegral.integral_div, integral_y_mul_g_sq hk.le, sub_div,
    div_self (ne_of_gt (mass_pos hk))]

theorem secondMoment_density {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, y ^ 2 * density k y) =
      (k - 1 / k - 2 * Real.log k) / mass k := by
  simp_rw [density, ← mul_div_assoc]
  rw [intervalIntegral.integral_div, integral_y_sq_mul_g_sq hk.le]

theorem secondMoment_density_le {k : ℝ} (hk : 1 < k) :
    (∫ y in 0..k - 1, y ^ 2 * density k y) ≤ k := by
  rw [secondMoment_density hk]
  apply (div_le_iff₀ (mass_pos hk)).mpr
  have hlog : 1 - 1 / k ≤ Real.log k := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / k by positivity)
    rw [Real.log_div (by norm_num) (ne_of_gt (by linarith : 0 < k))] at h
    simpa using (show 1 - 1 / k ≤ Real.log k by simpa using (neg_le_neg h))
  dsimp [mass]
  have hkn : k ≠ 0 := ne_of_gt (by linarith : 0 < k)
  have hmul : k * (1 - 1 / k) = k - 1 := by field_simp
  rw [hmul]
  have hinv : 1 / k ≤ 1 := (div_le_one (by linarith)).mpr hk.le
  linarith

end

end Erdos287.KernelIntegrals
