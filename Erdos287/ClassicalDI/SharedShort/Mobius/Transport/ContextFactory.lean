import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.WindowFactory
import Erdos287.ClassicalDI.SharedShort.NativeScales.PeriodCaps

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment Payment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Raw window, original column support/norm, and the template construct the entire transport context. -/
def Context.ofWindowInputs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x M : ℝ} (Aux WF : Finset ℕ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (auxBlock mainBlock S V H Y : ℕ) (w : WindowInputs N x auxBlock mainBlock S V H Y)
    (β : ℕ → ℂ) (hβ : ∀ m, ‖β m‖ ≤ x ^ IntervalMean.v)
    (hβsupport : ∀ m, m ∉ Ico V (2 * V) → β m = 0)
    (hM : 0 < M) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) :
    Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β where
  hx := hN.trans w.N_le_x
  N_le_x := w.N_le_x
  template_bound := hD
  M_pos := hM
  M_lower := hMl
  S_pos := w.S_pos
  V_pos := w.V_pos
  coefficient_norm := hβ
  coefficient_support := hβsupport
  node_fourier := w.node_fourier hN
  node_main_cap := w.node_main_cap hN
  period_cube := by
    intro d hd ell hell p hp
    exact NativeScales.cutoff_period_cube_M0 (hN.trans w.N_le_x) hN hD
      auxBlock mainBlock S d ell w.S_pos w.region w.Q_power w.R_power
        (gcdBound_power_M0 (hN.trans w.N_le_x) (mem_Icc.mp hd).2) p hp
  expanded_period := by
    intro d hd dL hdL ell hell p hp
    apply NativeScales.cutoff_expanded_period_M0 (hN.trans w.N_le_x) hN auxBlock mainBlock S d
      dL (rightDivisor d dL) ell (gcdBound_power_M0 (hN.trans w.N_le_x) (mem_Icc.mp hd).2) _ p hp
    rw [rightDivisor_coe d dL (mem_Icc.mp hd).1 hdL]
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hdL).1
  window := by
    intro d hd dL hdL ell hell negative
    exact w.window (A := A) (e := e) hN hD d hd dL ell hdL hell negative

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
