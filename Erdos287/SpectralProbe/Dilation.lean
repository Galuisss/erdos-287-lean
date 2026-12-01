module

public import Erdos287.SpectralProbe.Bump

/-! Concrete multiplicative probes and the fixed-level `1600` synthesis bound. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Finset PoincareBound MaassPoincare
open scoped Classical

def logIntegral (g : ℝ → ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), g y / y

theorem logIntegral_dilate (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    logIntegral (fun y => g (a * y)) = logIntegral g := by
  have heq {y : ℝ} (hy : 0 < y) : g (a * y) / y = a * (g (a * y) / (a * y)) := by field_simp
  unfold logIntegral
  calc
    _ = ∫ y in Ioi (0 : ℝ), a * (g (a * y) / (a * y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => heq hy)
    _ = a * ∫ y in Ioi (0 : ℝ), g (a * y) / (a * y) := integral_const_mul _ _
    _ = a * (a⁻¹ * ∫ y in Ioi (0 : ℝ), g y / y) := by
      rw [integral_comp_mul_left_Ioi (fun y => g y / y) 0 ha]
      simp only [mul_zero, smul_eq_mul]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

def scaledProbe (u s : ℝ) : ℂ := probe (s / u)

theorem scaledProbe_continuous (u : ℝ) : Continuous (scaledProbe u) :=
  probe_contDiff.continuous.comp (continuous_id.div_const u)

theorem scaledProbe_support {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : scaledProbe u s ≠ 0) :
    u ≤ s ∧ s ≤ 2 * u := by
  have h := probe_support hs
  exact ⟨by have hh := (le_div_iff₀ hu).mp h.1; linarith,
    (div_le_iff₀ hu).mp h.2⟩

theorem scaledProbe_mass {u : ℝ} (hu : 0 < u) :
    (∫ s in Ioi (0 : ℝ), probeR (s / u) / s) = 1 := by
  have h := logIntegral_dilate probeR (inv_pos.mpr hu)
  simpa only [logIntegral, inv_mul_eq_div] using h.trans probeR_mass

theorem scaledProbe_logMass_le {u : ℝ} (hu : 0 < u) : logMass (scaledProbe u) ≤ 5 / 3 := by
  change logMass (fun s => probe (s / u)) ≤ 5 / 3
  have h : logMass (fun s => probe (s / u)) = logMass probe := by
    simpa only [inv_mul_eq_div] using logMass_dilate probe (inv_pos.mpr hu)
  rw [h]
  exact probe_logMass_le

def probeHeight (N : ℕ) (P : ℝ) : ℝ := min (1 / 100) (P / N)

theorem probeHeight_pos {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 0 < P) : 0 < probeHeight N P := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact lt_min (by norm_num) (div_pos hP hN0)

theorem probeHeight_le (N : ℕ) (P : ℝ) : probeHeight N P ≤ 1 / 100 := min_le_left _ _

theorem geometric_constant_bound {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 0 < P) :
    1 + 2 * Real.pi * P / ((N : ℝ) * probeHeight N P) ≤ 960 * (1 + P / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu := probeHeight_pos hN hP
  have heq : 1 + 2 * Real.pi * P / ((N : ℝ) * probeHeight N P) =
      1 + 2 * Real.pi * (P / N) / probeHeight N P := by field_simp <;> ring
  rw [heq]
  let q := P / (N : ℝ)
  have hq : 0 < q := div_pos hP hN0
  change 1 + 2 * Real.pi * q / min (1 / 100) q ≤ 960 * (1 + q)
  by_cases hsmall : q ≤ 1 / 100
  · rw [min_eq_right hsmall, mul_div_cancel_right₀ _ hq.ne']
    nlinarith [Real.pi_le_four]
  · rw [min_eq_left (le_of_not_ge hsmall)]
    have hprod := mul_le_mul_of_nonneg_right Real.pi_le_four hq.le
    norm_num
    nlinarith only [hprod, hq]

def fixedVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ) (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Lp ℂ 2 (quotientArea N) :=
  scaledCombinationL2 hN I a (scaledProbe (probeHeight N P)) (scaledProbe_continuous _)
    (probeHeight_pos hN hP) hP (fun s hs => scaledProbe_support (probeHeight_pos hN hP) hs) hn0 hnP

theorem fixedVector_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ)
    (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖fixedVector hN I a P hP hn0 hnP‖ ^ 2 ≤
      1600 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  unfold fixedVector
  have h := scaledCombinationL2_norm_sq_le hN I a (scaledProbe (probeHeight N P))
    (scaledProbe_continuous _) (probeHeight_pos hN hP) hP
    (fun s hs => scaledProbe_support (probeHeight_pos hN hP) hs) hn0 hnP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu := probeHeight_pos hN hP
  have hK0 : 0 ≤ 1 + 2 * Real.pi * P / ((N : ℝ) * probeHeight N P) := by positivity
  have hprod := (mul_le_mul_of_nonneg_left (scaledProbe_logMass_le (probeHeight_pos hN hP)) hK0).trans
    (mul_le_mul_of_nonneg_right (geometric_constant_bound hN hP) (by norm_num : (0 : ℝ) ≤ 5 / 3))
  have htotal := mul_le_mul_of_nonneg_right hprod
    (Finset.sum_nonneg (fun n (_ : n ∈ I) => sq_nonneg ‖a n‖))
  apply h.trans
  convert htotal using 1 <;> ring

end

end Erdos287.SpectralProbe
