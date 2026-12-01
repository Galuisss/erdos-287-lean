import Erdos287.ClassicalDI.SharedShort.RootBoxBound
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.BoxData

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S : ℕ}
  {beta : ℕ → ℂ} {d : ℕ} {dL dR ell : ℕ+} {sign : ℤ}

/-- Closed analysis for the original full-root compatible box. -/
theorem native_box_source_bound_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hNx : N ≤ x)
    (B : BoxData A e N x Aux WF hN auxBlock mainBlock S beta d dL dR ell sign)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    ‖B.source f r hw hL hR‖ ^ 2 ≤
      (B.U * typeIISharedMellinMass (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)) ^ 2 *
        (B.Ps.card : ℝ) * B.Ms.card * B.Ts.card * N ^ (8 * DITail.omega) *
          ((x ^ IntervalMean.v) ^ 2 * B.Jmax ^ 2 * (3 + 2 * Real.log B.qF) ^ 2 *
            (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
              Payment.typeIISource B.Q ((2 : ℝ) ^ mainBlock / S) B.V B.Kt B.Y)) := by
  letI : NeZero B.qF := ⟨B.qF_pos.ne'⟩
  have hQs : ∀ q ∈ B.Qs, 0 < q := fun q hq => B.window.Q_pos.trans_le (mem_Ico.mp (B.window.Qs_window hq)).1
  simpa only [BoxData.source] using actual_root_box_bound_M0 hx hNx hN auxBlock mainBlock S
    f hf hAux hWF beta B.Ns B.Hs B.qF B.fourier_support B.Ps B.aux_support B.Ms B.Ts
    d dL dR ell B.d_pos B.window.S_pos sign r
    (fun p => (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ))
    B.M_pos B.T_pos B.Cmin_pos B.period_window B.t_window B.U hw hL hR B.row B.row_norm
    B.Cmax_pos B.period_ratio B.U_nonneg B.Jmax_nonneg B.coefficient_norm B.expanded_period
    B.Q B.V B.Kt B.Y B.V_pos B.Qs hQs B.window.Ns_window B.window.Hs_window
    B.aux_window B.aux_overlap B.m_window B.t_cap B.main_cap (B.geometry f)

end
end Erdos287.ClassicalDI.SharedShort
