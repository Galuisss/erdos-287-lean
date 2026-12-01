import Erdos287.ClassicalDI.Tests.LevelInversion
import Erdos287.SpectralProbe.MellinTwist
import Erdos287.BesselTransform.MellinTwist

/-! The exact Mellin separation of the genuine geometric level cutoff. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter BesselTransform
open SpectralProbe Tests
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false

def levelMellinPhase (Y L c s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * (Real.log (4 * Real.pi * Y / (c * L)) : ℂ))

theorem levelMellinPhase_norm (Y L c s : ℝ) : ‖levelMellinPhase Y L c s‖ = 1 := by
  simp [levelMellinPhase, Complex.norm_exp, Complex.mul_re]

lemma geometric_level_log_identity {Y L l c n m : ℝ} (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) :
    Real.log (l / L) = Real.log (4 * Real.pi * Y / (c * L)) +
      (Real.log n + Real.log m) / 2 -
        Real.log (Y * (4 * Real.pi * Real.sqrt (n * m) / (l * c))) := by
  rw [Real.log_div hl.ne' hL.ne', Real.log_div (by positivity : 4 * Real.pi * Y ≠ 0) (mul_pos hc hL).ne',
    Real.log_mul (by positivity : 4 * Real.pi ≠ 0) hY.ne', Real.log_mul hc.ne' hL.ne',
    Real.log_mul hY.ne' (by positivity : 4 * Real.pi * Real.sqrt (n * m) / (l * c) ≠ 0),
    Real.log_div (by positivity : 4 * Real.pi * Real.sqrt (n * m) ≠ 0) (mul_pos hl hc).ne',
    Real.log_mul (by positivity : 4 * Real.pi ≠ 0) (Real.sqrt_pos.mpr (mul_pos hn hm)).ne',
    Real.log_mul hl.ne' hc.ne', Real.log_sqrt (mul_pos hn hm).le, Real.log_mul hn.ne' hm.ne']
  ring

theorem geometric_level_mellin_phase {Y L l c n m : ℝ} (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) (s : ℝ) :
    Complex.exp (Complex.I * (s : ℂ) * (Real.log (l / L) : ℂ)) =
      levelMellinPhase Y L c s *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log n : ℂ)) *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log m : ℂ)) *
        logMellinPhase s (Real.log Y) (Real.log (4 * Real.pi * Real.sqrt (n * m) / (l * c))) := by
  have hx : 0 < 4 * Real.pi * Real.sqrt (n * m) / (l * c) := by positivity
  rw [geometric_level_log_identity hY hL hl hc hn hm, Real.log_mul hY.ne' hx.ne']
  unfold levelMellinPhase logMellinPhase
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem geometric_level_mellin_test {Y L l c n m : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) :
    Tests.levelWeight (Real.log (l / L)) * g.physical (4 * Real.pi * Real.sqrt (n * m) / (l * c)) =
      ∫ s : ℝ, Tests.levelFourierDensity s * levelMellinPhase Y L c s *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log n : ℂ)) *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log m : ℂ)) *
        (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt (n * m) / (l * c)) := by
  have hx : 0 < 4 * Real.pi * Real.sqrt (n * m) / (l * c) := by positivity
  rw [← Tests.levelFourierDensity_inversion, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [geometric_level_mellin_phase hY hL hl hc hn hm s, LogTest.mellinTwist_physical g s hY hx]
  simp only [logMellinPhase, Real.log_mul hY.ne' hx.ne']
  ac_rfl

theorem geometric_level_mellin_coefficients {Y L l c : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (a b : ℤ → ℂ) :
    star (a m) * b n * (Tests.levelWeight (Real.log (l / L)) *
      g.physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c))) =
      ∫ s : ℝ, Tests.levelFourierDensity s * levelMellinPhase Y L c s *
        star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
          (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [geometric_level_mellin_test g hY hL hl hc hnR hmR, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  have hnA : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hn.le]
  have hmA : (m.natAbs : ℝ) = (m : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hm.le]
  have he : star (Complex.exp (Complex.I * ((-s / 2 : ℝ) : ℂ) * (Real.log (m.natAbs : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, hmA]
    congr 1
    push_cast
    ring
  simp only [spectralTwist, star_mul', he, hnA]
  ac_rfl

end
end Erdos287.ClassicalDI.IntervalMean
