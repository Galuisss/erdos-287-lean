module

public import Erdos287.SpectralGap.IntervalH1Bounds
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set Metric

noncomputable section

/-- Restrictions of actual complex `C¹` functions with specified interval `L²` value and derivative
budgets. -/
def intervalH1Family (a b C D : ℝ) : Set (BoundedContinuousFunction (Icc a b) ℂ) :=
  {f | ∃ F F' : ℝ → ℂ, ContinuousOn F (Icc a b) ∧ ContinuousOn F' (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivAt F (F' t) t) ∧ (∀ t, f t = F t) ∧
    (∫ t in a..b, ‖F t‖ ^ 2) ≤ C ∧ (∫ t in a..b, ‖F' t‖ ^ 2) ≤ D}

/-- The one-dimensional Rellich compactness needed for the genuine height Fourier coefficients.
Both budgets refer to actual interval integrals of the original functions. -/
theorem isCompact_closure_intervalH1Family {a b C D : ℝ} (hab : a < b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : IsCompact (closure (intervalH1Family a b C D)) := by
  let B := 2 * C / (b - a) + 2 * (b - a) * D
  let R := 1 + B
  have hL : 0 < b - a := sub_pos.mpr hab
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hin : ∀ (f : BoundedContinuousFunction (Icc a b) ℂ) (t : Icc a b),
      f ∈ intervalH1Family a b C D → f t ∈ closedBall 0 R := by
    intro f t hf
    obtain ⟨F, F', hF, hF', hder, hval, hmass, henergy⟩ := hf
    have hh := interval_H1_value_bound hab hF hF' hder t.property
    have hnorm : ‖F t‖ ^ 2 ≤ B := by
      apply (mul_le_mul_iff_right₀ hL).mp
      have hLB : (b - a) * B = 2 * C + 2 * (b - a) ^ 2 * D := by
        dsimp only [B]
        field_simp
      rw [hLB]
      nlinarith [mul_le_mul_of_nonneg_left henergy (sq_nonneg (b - a))]
    rw [mem_closedBall, dist_zero_right, hval]
    dsimp only [R]
    nlinarith [norm_nonneg (F t)]
  have hequi : Equicontinuous ((↑) : intervalH1Family a b C D → Icc a b → ℂ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε ^ 2 / (D + 1), by positivity, ?_⟩
    intro y hxy f
    obtain ⟨F, F', hF, hF', hder, hval, hmass, henergy⟩ := f.property
    have hh := interval_H1_modulus_of_range hab.le hF hF' hder x.property y.property
    have hnorm : ‖F x - F y‖ ^ 2 ≤ |x.val - y.val| * D :=
      hh.trans (mul_le_mul_of_nonneg_left henergy (abs_nonneg _))
    have hdist : |x.val - y.val| < ε ^ 2 / (D + 1) := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hxy
    have hscaled := (lt_div_iff₀ (show 0 < D + 1 by linarith)).mp hdist
    change dist (f.val x) (f.val y) < ε
    rw [hval, hval, dist_eq_norm]
    nlinarith [norm_nonneg (F x - F y), abs_nonneg (x.val - y.val)]
  exact BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) R)
    (isCompact_closedBall _ _) (intervalH1Family a b C D) hin hequi

end

end Erdos287.SpectralGap
