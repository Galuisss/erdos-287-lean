import Erdos287.ClassicalDI.SharedShort.ContextPayment
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Assembly

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S V H Y : ℕ} {beta : ℕ → ℂ}

/-- The actual finite source cells are paid together, reserving room for the sharp first tail. -/
theorem context_finite_source_half_M0
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y beta)
    {θ ξ ν ρ : ℝ} (s : ContextScales g θ ξ ν ρ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (Yphysical : ℕ) (hYphysical : 0 < Yphysical)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRY : R ≤ 2 * Yphysical) :
    4 * ‖g.source f DICutoff.order (typeILongWidth N Yphysical) L R‖ ≤
      (x * V / S) * x ^ (-(τ / 4)) := by
  rw [g.source_eq_cells f DICutoff.order
    (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR]
  exact context_native_cells_half_M0 g s f hf hAux hWF Yphysical hYphysical hL hR hLR hratio hRY

end
end Erdos287.ClassicalDI.SharedShort
