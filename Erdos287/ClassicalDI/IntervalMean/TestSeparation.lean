import Erdos287.ClassicalDI.Tests.DensityInversion
import Erdos287.ClassicalDI.IntervalMean.RectangleMean

/-! Exact logarithmic Fourier separation of the concrete initial trace test. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset

def testMellinCenter (Y : ℝ) (q : ℕ+) : ℝ :=
  Real.log (4 * Real.pi) - Real.log (q : ℝ) + Real.log (1000 * Y)

theorem test_log_identity {Y n m : ℝ} (hY : 0 < Y) (hn : 0 < n) (hm : 0 < m) (q : ℕ+) :
    Real.log (4 * Real.pi * Real.sqrt (n * m) / (q : ℝ)) + Real.log (1000 * Y) =
      testMellinCenter Y q + (Real.log n + Real.log m) / 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  rw [Real.log_div (by positivity) hq.ne', Real.log_mul (by positivity)
    (Real.sqrt_pos.mpr (mul_pos hn hm)).ne', Real.log_sqrt (mul_pos hn hm).le,
    Real.log_mul hn.ne' hm.ne']
  unfold testMellinCenter
  ring

theorem unitPhase_add (x y : ℝ) : unitPhase (x + y) = unitPhase x * unitPhase y := by
  unfold unitPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem star_logPhase (t x : ℝ) : star (logPhase t x) = logPhase (-t) x := by
  unfold logPhase unitPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem phi_fourier_separation {Y n m : ℝ} (hY : 0 < Y) (hn : 0 < n) (hm : 0 < m) (q : ℕ+) :
    (Tests.phi Y (4 * Real.pi * Real.sqrt (n * m) / (q : ℝ)) : ℂ) =
      ∫ t : ℝ, Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
        logPhase (t / 2) n * logPhase (t / 2) m := by
  have hx : 0 < 4 * Real.pi * Real.sqrt (n * m) / (q : ℝ) := by
    have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
    positivity
  rw [Tests.phi, if_pos hx]
  change Tests.densityComplex _ = _
  rw [test_log_identity hY hn hm, ← Tests.densityFourierDensity_inversion]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have he : Complex.exp (Complex.I * (t : ℂ) *
      ((testMellinCenter Y q + (Real.log n + Real.log m) / 2 : ℝ) : ℂ)) =
      unitPhase (t * testMellinCenter Y q) * logPhase (t / 2) n * logPhase (t / 2) m := by
    unfold logPhase unitPhase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change Tests.densityFourierDensity t * Complex.exp (Complex.I * (t : ℂ) *
      ((testMellinCenter Y q + (Real.log n + Real.log m) / 2 : ℝ) : ℂ)) =
    Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      logPhase (t / 2) n * logPhase (t / 2) m
  rw [he]
  ring

theorem phi_fourier_integrable (Y : ℝ) (q : ℕ+) (n m : ℝ) :
    Integrable (fun t : ℝ => Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      logPhase (t / 2) n * logPhase (t / 2) m) := by
  have hc : Continuous (fun t : ℝ => Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      logPhase (t / 2) n * logPhase (t / 2) m) := by
    have hd := Tests.densityFourierDensity_continuous
    unfold logPhase unitPhase
    fun_prop
  apply Tests.densityFourierDensity_integrable.norm.mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simp only [norm_mul, unitPhase_norm, logPhase_norm, mul_one]
  exact le_refl _

theorem positiveTwistedRectangle_eq_sum (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    positiveTwistedRectangle q A B M N t =
      ∑ j ∈ range M, ∑ k ∈ range N,
        logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k) *
          (by
            letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
            exact Kloosterman.sum (q : ℕ)
              ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ)))
              ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ)))) := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  unfold positiveTwistedRectangle positiveTwistedColumn twistedIntervalFourier modulusUnits Kloosterman.sum
  simp only [sum_mul, mul_sum, AddChar.map_add_eq_mul]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro u hu
  rw [mul_comm (u : ZMod (q : ℕ)) ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ))),
    mul_comm (↑u⁻¹ : ZMod (q : ℕ)) ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ)))]
  ring

end
end Erdos287.ClassicalDI.IntervalMean
