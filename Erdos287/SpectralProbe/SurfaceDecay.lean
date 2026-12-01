import Erdos287.SpectralProbe.SurfaceWindows
import Erdos287.SpectralProbe.MeasureDecay

/-! Uniform regular-spectrum decay estimates for every actual bounded-band coefficient vector. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem fixed_regular_decaying_surface_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤
        (Real.exp 300000 + 4000000) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let E : ℝ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  apply (decaying_regular_integral_of_windows _ U hE ?_ ?_).trans_eq
    (by dsimp only [E]; ring)
  · have hh := fixed_regular_surface_low_window hN U (lowRegularWindow U) (measurableSet_lowRegularWindow U)
      (fun r hr => ⟨by linarith [hr.1.1], hr.1.2⟩) (fun r hr => hr.1.1) I a hP hn0 hnP (fun r hr => hr.2)
    simpa only [E, mul_assoc] using hh
  · intro j
    have hh := fixed_regular_surface_high_window hN U (highRegularWindow U j) (measurableSet_highRegularWindow U j)
      (fun r hr => ⟨by linarith [hr.1.1], hr.1.2⟩) (fun r hr => hr.1.1) I a hP hn0 hnP
      (show 0 ≤ (j : ℝ) + 1 / 2 by positivity) (fun r hr => by
        refine ⟨hr.2.1.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hr.2.2.1, hr.2.2.2])
    simpa only [E, mul_assoc] using hh

lemma regular_decay_constant_bound : Real.exp 300000 + 4000000 ≤ Real.exp 301000 := by
  have he0 : (150001 : ℝ) ≤ Real.exp 150000 := by linarith [Real.add_one_le_exp (150000 : ℝ)]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 150001) he0 2
  have heq : Real.exp (150000 : ℝ) ^ 2 = Real.exp 300000 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [heq] at hs
  have he : (4000000 : ℝ) ≤ Real.exp 300000 := by norm_num at hs; linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
  have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_pos 300000).le
  rw [← Real.exp_add] at hm
  norm_num at hm
  linarith

theorem fixed_regular_decaying_surface_large_sieve {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  apply (fixed_regular_decaying_surface_bound hN U I a hP hn0 hnP).trans
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right regular_decay_constant_bound hmass

end

end Erdos287.SpectralProbe
