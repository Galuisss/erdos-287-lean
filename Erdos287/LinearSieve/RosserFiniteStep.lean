import Erdos287.LinearSieve.RosserFiniteSupport

open Finset MeasureTheory
open scoped Classical

namespace Erdos287.LinearSieve

/-- A lower cutoff below every prime removes the exact prefix entirely. -/
theorem rosserDefectPrefix_eq_zero_of_support (P : Finset ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hsupport : ∀ p ∈ P, a < p) (z : ℕ) (upper : Bool) (D : ℝ) :
    rosserDefectPrefix P z upper D ⌊a⌋₊ = 0 := by
  unfold rosserDefectPrefix
  apply sum_eq_zero
  intro p hp
  have hpP : p ∉ P := by
    intro hpP
    have hpf : p ≤ ⌊a⌋₊ := by have := mem_range.mp hp; omega
    have hpa : (p : ℝ) ≤ a := (Nat.cast_le.mpr hpf).trans (Nat.floor_le ha)
    exact (hsupport p hpP).not_ge hpa
  simp [buchstabCoefficient, hpP]

/-- A supported active recursion has no unresolved small-prime term. -/
theorem rosserRelativeDefect_le_weighted_of_support (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 0 ≤ a) (hsupport : ∀ p ∈ P, a < p)
    (z : ℕ) (haz : a ≤ z) (upper : Bool) (D : ℝ) (f : ℝ → ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2))
    (hmajor : ∀ p ∈ Ioc ⌊a⌋₊ z, p ∈ P →
      rosserRelativeDefect P p (!upper) (D / p) ≤ f p) :
    rosserRelativeDefect P (z + 1) upper D ≤
      ∑ p ∈ Ioc ⌊a⌋₊ z, f p * buchstabCoefficient P z p := by
  have h := rosserRelativeDefect_le_prefix_add_weighted P hP hodd z ⌊a⌋₊
    (by simpa using Nat.floor_mono haz) upper D f hactive hmajor
  simpa only [rosserDefectPrefix_eq_zero_of_support P a ha hsupport, zero_add] using h

/-- The total normalized prime mass costs at most twice the logarithmic
length when the starting logarithm absorbs the density constant. -/
theorem sum_buchstabCoefficient_le_log_ratio (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (z : ℕ) (ha : 2 ≤ a) (haz : a ≤ z)
    (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ)) :
    (∑ p ∈ Ioc ⌊a⌋₊ z, buchstabCoefficient P z p) ≤
      2 * (Real.log z / Real.log a) := by
  rw [show (∑ p ∈ Ioc ⌊a⌋₊ z, buchstabCoefficient P z p) =
    sieveProduct P primeDensity (⌊a⌋₊ + 1) /
      sieveProduct P primeDensity (z + 1) - 1 from
    sum_normalized_buchstab_mass P hP hodd _ _ (by simpa using Nat.floor_mono haz)]
  have hl : 2048 ≤ Real.log a := hlog.trans (log_floor_cutoff_bounds a ha).2.1
  have hb := primeDensity_real_ratio_le_generic P hP hodd ha haz (by linarith)
  simp only [Nat.floor_natCast] at hb
  have hfac : 1 + 2048 / Real.log a ≤ 2 := by
    have : 2048 / Real.log a ≤ (1 : ℝ) := (div_le_one (by linarith)).mpr hl
    linarith
  have hr : 0 ≤ Real.log (z : ℝ) / Real.log a := by
    apply div_nonneg
    · exact Real.log_nonneg (by linarith)
    · linarith
  have hh := hb.trans (mul_le_mul_of_nonneg_right hfac hr)
  linarith

/-- An additive child error propagates through the actual finite mass. -/
theorem rosserRelativeDefect_le_continuous_sum_add_error (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 2 ≤ a) (hsupport : ∀ p ∈ P, a < p)
    (z : ℕ) (haz : a ≤ z) (upper : Bool) (D e : ℝ) (H : ℝ → ℝ)
    (he : 0 ≤ e) (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ))
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2))
    (hmajor : ∀ p ∈ Ioc ⌊a⌋₊ z, p ∈ P →
      rosserRelativeDefect P p (!upper) (D / p) ≤ H (sieveParameter D p) + e) :
    rosserRelativeDefect P (z + 1) upper D ≤
      (∑ p ∈ Ioc ⌊a⌋₊ z, H (sieveParameter D p) * buchstabCoefficient P z p) +
        e * (2 * (Real.log z / Real.log a)) := by
  have hb := rosserRelativeDefect_le_weighted_of_support P hP hodd a
    (by linarith) hsupport z haz upper D (fun t => H (sieveParameter D t) + e) hactive hmajor
  have heq : (∑ p ∈ Ioc ⌊a⌋₊ z,
      (H (sieveParameter D p) + e) * buchstabCoefficient P z p) =
      (∑ p ∈ Ioc ⌊a⌋₊ z, H (sieveParameter D p) * buchstabCoefficient P z p) +
        e * (∑ p ∈ Ioc ⌊a⌋₊ z, buchstabCoefficient P z p) := by
    simp only [add_mul, sum_add_distrib, mul_sum]
  rw [heq] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_buchstabCoefficient_le_log_ratio P hP hodd a z ha haz hlog) he))

theorem upperContinuousError_le_eight (s : ℝ) (hs : 1 < s) :
    upperContinuousError s ≤ 8 := by
  by_cases hs2 : 2 ≤ s
  · have h := (upperContinuousError_bounds s hs).2
    rw [min_eq_right hs2] at h
    norm_num at h
    linarith
  · have hc : linearSieveInitialConstant ≤ 9 := by
      have h := (upperContinuousError_bounds 3 (by norm_num)).2
      norm_num at h
      unfold linearSieveInitialConstant
      linarith
    rw [upperContinuousError_initial s hs (by linarith)]
    have hpos : 0 ≤ linearSieveInitialConstant := by
      linarith [linearSieveInitialConstant_ge_three]
    have h := div_le_self hpos hs.le
    linarith

/-- One smooth upper step, with a numerical local error. -/
theorem rosserRelativeDefect_smooth_upper_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 2 ≤ a) (hsupport : ∀ p ∈ P, a < p)
    (z : ℕ) (haz : a ≤ z) (D e : ℝ) (hD : 1 < D) (he : 0 ≤ e)
    (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ)) (hs : 3 < sieveParameter D z)
    (hmajor : ∀ p ∈ Ioc ⌊a⌋₊ z, p ∈ P →
      rosserRelativeDefect P p false (D / p) ≤
        lowerContinuousError (sieveParameter D p - 1) + e) :
    rosserRelativeDefect P (z + 1) true D ≤
      upperContinuousError (sieveParameter D z) + 32768 / Real.log a +
        e * (2 * (Real.log z / Real.log a)) := by
  have h := rosserRelativeDefect_le_continuous_sum_add_error P hP hodd a ha hsupport
    z haz true D e (fun s => lowerContinuousError (s - 1)) he hlog (by simp) hmajor
  have hb := (weighted_buchstab_continuous_errors_bound_generic D a z hD ha
    (by linarith) haz P hP hodd).1 hs
  have h0 : 0 < Real.log a := Real.log_pos (by linarith)
  have hc := (lowerContinuousError_bounds (sieveParameter D z - 1) (by linarith)).2
  have hcorr : 4096 * lowerContinuousError (sieveParameter D z - 1) / Real.log a ≤
      32768 / Real.log a := by
    apply div_le_div_of_nonneg_right _ h0.le
    linarith
  exact h.trans (add_le_add (hb.trans (add_le_add le_rfl hcorr)) le_rfl)

/-- One smooth lower step, with a numerical local error. -/
theorem rosserRelativeDefect_smooth_lower_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 2 ≤ a) (hsupport : ∀ p ∈ P, a < p)
    (z : ℕ) (haz : a ≤ z) (D e : ℝ) (hD : 1 < D) (he : 0 ≤ e)
    (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ)) (hs : 2 < sieveParameter D z)
    (hactive : D > ((z + 1 : ℕ) : ℝ) ^ 2)
    (hmajor : ∀ p ∈ Ioc ⌊a⌋₊ z, p ∈ P →
      rosserRelativeDefect P p true (D / p) ≤
        upperContinuousError (sieveParameter D p - 1) + e) :
    rosserRelativeDefect P (z + 1) false D ≤
      lowerContinuousError (sieveParameter D z) + 32768 / Real.log a +
        e * (2 * (Real.log z / Real.log a)) := by
  have h := rosserRelativeDefect_le_continuous_sum_add_error P hP hodd a ha hsupport
    z haz false D e (fun s => upperContinuousError (s - 1)) he hlog
    (by rintro ⟨_, hstop⟩; linarith) hmajor
  have hb := (weighted_buchstab_continuous_errors_bound_generic D a z hD ha
    (by linarith) haz P hP hodd).2 hs
  have hc := upperContinuousError_le_eight (sieveParameter D z - 1) (by linarith)
  have hcorr : 4096 * upperContinuousError (sieveParameter D z - 1) / Real.log a ≤
      32768 / Real.log a := by
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by linarith))
    linarith
  exact h.trans (add_le_add (hb.trans (add_le_add le_rfl hcorr)) le_rfl)

end Erdos287.LinearSieve
