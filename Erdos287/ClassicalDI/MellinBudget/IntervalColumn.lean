import Erdos287.ClassicalDI.MellinBudget.FrequencyInterval
import Erdos287.ClassicalDI.MellinBudget.SourceAbel
import Erdos287.ClassicalDI.IntervalMean.Twist

namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open MeasureTheory Finset SpectralProbe PairPrimeMoment
open scoped ComplexConjugate
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem phase_interval_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    IntervalMean.mean L Y I
      (fun n => geometricMellinPhase t ((n.natAbs : ℝ) / P)) hn0 ≤
        (1 + |2 * Real.pi * t| * Real.log 2) ^ 2 *
          IntervalMean.intervalSup L Y P hY := by
  rw [mean_phase_eq_twist L hP hY I hn0 t]
  exact IntervalMean.interval_twist_bound L Y hY hP hI hIP (2 * Real.pi * t) hn0

theorem source_firstColumn_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℂ) :
    IntervalMean.mean L Y I
      (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)) hn0 ≤
        abelCost ξ * IntervalMean.intervalSup L Y P hY := by
  have hh := phase_interval_mean_bound L Y hY hP hI hIP hn0 ((ξ.re + ξ.im) / 2)
  simpa only [abelCost,
    show 2 * Real.pi * ((ξ.re + ξ.im) / 2) = Real.pi * (ξ.re + ξ.im) by ring] using hh

theorem geometricMellinPhase_star (t x : ℝ) :
    star (geometricMellinPhase t x) = geometricMellinPhase (-t) x := by
  simp only [geometricMellinPhase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem negative_phase_interval_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    IntervalMean.mean L Y (I.image (fun n => -n))
      (fun n => geometricMellinPhase t ((n.natAbs : ℝ) / P))
      (SpectralProbe.Conjugation.negate_nonzero I hn0) ≤
        (1 + |2 * Real.pi * t| * Real.log 2) ^ 2 *
          IntervalMean.intervalSup L Y P hY := by
  have he := mean_negate L Y I
    (fun n => geometricMellinPhase (-t) ((n.natAbs : ℝ) / P)) hn0
  simp only [Int.natAbs_neg, geometricMellinPhase_star, neg_neg] at he
  rw [← he]
  have hh := phase_interval_mean_bound L Y hY hP hI hIP hn0 (-t)
  simpa only [mul_neg, abs_neg] using hh

theorem source_negative_firstColumn_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℂ) :
    IntervalMean.mean L Y (I.image (fun n => -n))
      (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
      (SpectralProbe.Conjugation.negate_nonzero I hn0) ≤
        abelCost ξ * IntervalMean.intervalSup L Y P hY := by
  have hh := negative_phase_interval_mean_bound L Y hY hP hI hIP hn0
    ((ξ.re + ξ.im) / 2)
  simpa only [abelCost,
    show 2 * Real.pi * ((ξ.re + ξ.im) / 2) = Real.pi * (ξ.re + ξ.im) by ring] using hh

end

end Erdos287.ClassicalDI.MellinBudget
