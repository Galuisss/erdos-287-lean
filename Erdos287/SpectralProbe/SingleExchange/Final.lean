import Erdos287.SpectralProbe.SingleExchange.Limits

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- One actual modulus exchange, conditional only on disappearance of the original radial bad band. -/
theorem positive_once_exchange_bound {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y)
    (hC : 1 ≤ P * Y / L) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnPlo : ∀ n ∈ I, P ≤ (n : ℝ)) (hnPhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T → RadialGap N.pos T I (fun n hnI => (hn n hnI).ne')) :
    exceptionalRealMean L U Y I a (fun n hnI => (hn n hnI).ne') ≤
      Real.exp 1000000 * (1 + Real.log (2 * Y)) *
        ((L + P + P * Y / L) * coefficientMass I a +
          exceptionalDyadicTwistSup (P * Y / L) U Y I a (fun n hnI => (hn n hnI).ne')) := by
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P := by
    intro n hnI
    rw [Nat.cast_natAbs, abs_of_pos (hn n hnI)]
    exact hnPhi n hnI
  let B := Real.exp 1000000 * (1 + Real.log (2 * Y)) *
    ((L + P + P * Y / L) * coefficientMass I a + exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0)
  have hr := traceResidual_tendsto_zero hL0 hP0 hY U hU I a hn hnPlo hnPhi hgap
  have hl : Tendsto (fun j : ℕ => B + 16 * (traceResidual hY L P (j : ℝ) I a hn0).re) atTop (𝓝 B) := by
    have hh := (tendsto_const_nhds (x := B)).add ((Complex.continuous_re.tendsto (0 : ℂ)).comp hr |>.const_mul 16)
    simpa only [Complex.zero_re, mul_zero, add_zero, Function.comp_apply] using hh
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjq : 1 / 4 ≤ (j : ℝ) := by linarith
  have hm := exceptionalMean_le_budget_residual hL0 hP0 hY hjq hU I a hn hnP
    (fun l hl => hgap l (j : ℝ) hjq)
  have hb := spectralBudgetAt_bound hL0 hP0 hY hjq hU I a hn hnP
  change 16 * spectralBudgetAt hY L P (j : ℝ) I a hn0 ≤ B at hb
  linarith

end
end Erdos287.SpectralProbe.SingleExchange
