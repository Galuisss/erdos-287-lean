import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Phase

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem physicalLogPhase_add (s t x : ℝ) :
    physicalLogPhase (s + t) x = physicalLogPhase s x * physicalLogPhase t x := by
  unfold physicalLogPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem physicalLogPhase_neg (s x : ℝ) :
    physicalLogPhase (-s) x = star (physicalLogPhase s x) := by
  simp only [physicalLogPhase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem physicalLogPhase_mul (s : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    physicalLogPhase s (x * y) = physicalLogPhase s x * physicalLogPhase s y := by
  unfold physicalLogPhase
  rw [Real.log_mul hx.ne' hy.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem physicalLogPhase_window_pair (s t : ℝ) {M u m n : ℝ}
    (hM : 0 < M) (hu : 0 < u) (hm : 0 < m) (hn : 0 < n) :
    physicalLogPhase (2 * Real.pi * s) (u * m) *
        star (physicalLogPhase (2 * Real.pi * t) (u * n)) =
      physicalLogPhase (2 * Real.pi * (s - t)) M *
        physicalLogPhase (2 * Real.pi * s) m *
        star (physicalLogPhase (2 * Real.pi * t) n) *
        physicalLogPhase (2 * Real.pi * (s - t)) (u / M) := by
  rw [physicalLogPhase_mul _ hu hm, physicalLogPhase_mul _ hu hn,
    star_mul, ← physicalLogPhase_neg, ← physicalLogPhase_neg]
  have hτ : 2 * Real.pi * (s - t) = 2 * Real.pi * s + -(2 * Real.pi * t) := by ring
  have he : physicalLogPhase (2 * Real.pi * (s - t)) M *
      physicalLogPhase (2 * Real.pi * (s - t)) (u / M) =
        physicalLogPhase (2 * Real.pi * s) u * physicalLogPhase (-(2 * Real.pi * t)) u := by
    rw [← physicalLogPhase_mul _ hM (div_pos hu hM), mul_div_cancel₀ _ hM.ne', hτ,
      physicalLogPhase_add]
  calc
    _ = (physicalLogPhase (2 * Real.pi * s) m * physicalLogPhase (-(2 * Real.pi * t)) n) *
        (physicalLogPhase (2 * Real.pi * s) u * physicalLogPhase (-(2 * Real.pi * t)) u) := by ring
    _ = _ := by rw [← he]; ring

end

end Erdos287.PairPrimeMoment
