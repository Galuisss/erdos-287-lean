import Erdos287.ClassicalDI.IntervalMean.LevelMellinIdentity
import Erdos287.Kloosterman
import Erdos287.SpectralProbe.LevelMellinSum

/-! Absolute finite Mellin exchange for the actual level-product Kloosterman geometry. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter BesselTransform
open SpectralProbe Tests
open scoped Topology

set_option backward.isDefEq.respectTransparency false

theorem geometric_level_mellin_integrable {Y L l c : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) {n m : ℤ}
    (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    Integrable (fun s : ℝ ↦ Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
      (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c))) := by
  let x := 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 < x := by dsimp [x]; positivity
  have htw (s : ℝ) : ‖(g.mellinTwist s).physical x‖ = ‖g.physical x‖ := by
    rw [LogTest.mellinTwist_physical g s hY hx, norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hcont : Continuous (fun s : ℝ ↦ Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n * (g.mellinTwist s).physical x) := by
    simp_rw [LogTest.mellinTwist_physical g _ hY hx]
    unfold levelMellinPhase spectralTwist
    have hd := Tests.levelFourierDensity_continuous
    fun_prop
  apply (Tests.levelFourierDensity_integrable.norm.mul_const
    (‖a m‖ * ‖b n‖ * ‖g.physical x‖)).mono' hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  simp only [norm_mul, norm_star, spectralTwist_norm, levelMellinPhase_norm, mul_one, htw]
  exact le_of_eq (by ring)

abbrev positiveKloostermanCoefficient := SpectralProbe.positiveKloostermanCoefficient

abbrev levelKloostermanCoefficient := SpectralProbe.levelKloostermanCoefficient

theorem levelKloostermanCoefficient_comm (l c : ℕ+) (n m : ℤ) :
    levelKloostermanCoefficient l c n m = levelKloostermanCoefficient c l n m := by
  exact congrArg (fun q : ℕ+ ↦ positiveKloostermanCoefficient q n m) (mul_comm l c)

theorem finite_level_mellin_exchange {Y L : ℝ} (g : LogTest Y) (hY : 0 < Y) (hL : 0 < L)
    (S T : Finset ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    (∑ l ∈ S, ∑ c ∈ T, levelKloostermanCoefficient l c n m *
      (star (a m) * b n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
        g.physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))))) =
      ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ T, levelMellinPhase Y L c s *
          ∑ l ∈ S, levelKloostermanCoefficient l c n m *
            star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
            (g.mellinTwist s).physical
              (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) := by
  classical
  let F : ℕ+ → ℕ+ → ℝ → ℂ := fun l c s ↦ levelKloostermanCoefficient l c n m *
    (Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
      (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))))
  have hp (k : ℕ+) : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hF (l c : ℕ+) : Integrable (F l c) :=
    (geometric_level_mellin_integrable g hY hL (hp l) (hp c) hn hm a b).const_mul _
  calc
    _ = ∑ c ∈ T, ∑ l ∈ S, ∫ s : ℝ, F l c s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro l hl
      rw [geometric_level_mellin_coefficients g hY hL (hp l) (hp c) hn hm a b]
      exact (integral_const_mul _ _).symm
    _ = ∫ s : ℝ, ∑ c ∈ T, ∑ l ∈ S, F l c s := by
      rw [integral_finsetSum T (fun c hc ↦ integrable_finsetSum S (fun l hl ↦ hF l c))]
      apply Finset.sum_congr rfl
      intro c hc
      exact (integral_finsetSum S (fun l hl ↦ hF l c)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro l hl
      dsimp only [F]
      ring

end
end Erdos287.ClassicalDI.IntervalMean
