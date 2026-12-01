module

public import Erdos287.SpectralProbe.Dilation

/-! Genuine phase-matched logarithmic probes in the actual quotient Hilbert space. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped Topology

def multiplicativePhase (t s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (Real.log s : ℂ))

lemma norm_multiplicativePhase (t s : ℝ) : ‖multiplicativePhase t s‖ = 1 := by
  simp [multiplicativePhase, Complex.norm_exp]

def chirpedProbe (t u s : ℝ) : ℂ := scaledProbe u s * multiplicativePhase t (s / u)

lemma norm_chirpedProbe (t u s : ℝ) : ‖chirpedProbe t u s‖ = ‖scaledProbe u s‖ := by
  rw [chirpedProbe, norm_mul, norm_multiplicativePhase, mul_one]

lemma chirpedProbe_support (t : ℝ) {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : chirpedProbe t u s ≠ 0) :
    u ≤ s ∧ s ≤ 2 * u :=
  scaledProbe_support hu (left_ne_zero_of_mul hs)

lemma chirpedProbe_continuous (t : ℝ) {u : ℝ} (hu : 0 < u) : Continuous (chirpedProbe t u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : u ≤ s
  · have hs0 : 0 < s / u := div_pos (hu.trans_le hs) hu
    have hlog : ContinuousAt (fun s : ℝ => Real.log (s / u)) s :=
      (continuous_id.div_const u).continuousAt.log hs0.ne'
    have hphase : ContinuousAt (fun s : ℝ => multiplicativePhase t (s / u)) s := by
      unfold multiplicativePhase
      exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hlog)).cexp
    exact (scaledProbe_continuous u).continuousAt.mul hphase
  · have hsu : s < u := lt_of_not_ge hs
    have heq : chirpedProbe t u =ᶠ[𝓝 s] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hsu] with x hx
      have hz : scaledProbe u x = 0 := by
        by_contra hn
        exact (not_le_of_gt hx) (scaledProbe_support hu hn).1
      simp only [chirpedProbe, hz, zero_mul, Pi.zero_apply]
    exact continuousAt_const.congr_of_eventuallyEq heq

lemma chirpedProbe_logMass_le (t : ℝ) {u : ℝ} (hu : 0 < u) : logMass (chirpedProbe t u) ≤ 5 / 3 := by
  unfold logMass
  simp_rw [norm_chirpedProbe]
  exact scaledProbe_logMass_le hu

def chirpedVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ) (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (t : ℝ) :
    Lp ℂ 2 (quotientArea N) :=
  scaledCombinationL2 hN I a (chirpedProbe t (1 / 1000)) (chirpedProbe_continuous t (by norm_num))
    (by norm_num) hP (fun s hs => chirpedProbe_support t (by norm_num : (0 : ℝ) < 1 / 1000) hs) hn0 hnP

theorem chirpedVector_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ)
    (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (t : ℝ) :
    ‖chirpedVector hN I a P hP hn0 hnP t‖ ^ 2 ≤
      14000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h := scaledCombinationL2_norm_sq_le hN I a (chirpedProbe t (1 / 1000))
    (chirpedProbe_continuous t (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 1000) hP
    (fun s hs => chirpedProbe_support t (by norm_num : (0 : ℝ) < 1 / 1000) hs) hn0 hnP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : 0 ≤ 1 + 2 * Real.pi * P / ((N : ℝ) * (1 / 1000)) := by positivity
  have hprod := mul_le_mul_of_nonneg_left (chirpedProbe_logMass_le t (by norm_num : (0 : ℝ) < 1 / 1000)) hK0
  have hconst : (1 + 2 * Real.pi * P / ((N : ℝ) * (1 / 1000))) * (5 / 3) ≤ 14000 * (1 + P / N) := by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four (div_pos hP hN0).le
    have heq : 2 * Real.pi * P / ((N : ℝ) * (1 / 1000)) = 2000 * Real.pi * (P / N) := by field_simp; ring
    rw [heq]
    nlinarith [div_pos hP hN0]
  exact h.trans (mul_le_mul_of_nonneg_right (hprod.trans hconst)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end

end Erdos287.SpectralProbe
