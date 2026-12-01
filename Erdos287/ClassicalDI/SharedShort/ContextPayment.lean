import Erdos287.ClassicalDI.SharedShort.NativeBoxSum
import Erdos287.ClassicalDI.SharedShort.NativeScales.Factory
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Indices

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S V H Y : ℕ} {beta : ℕ → ℂ}

/-- The actual finite source cells are paid together, reserving room for the sharp first tail. -/
theorem context_native_cells_half_M0
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y beta)
    {θ ξ ν ρ : ℝ} (s : ContextScales g θ ξ ν ρ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (Yphysical : ℕ) (hYphysical : 0 < Yphysical)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRY : R ≤ 2 * Yphysical) :
    4 * ‖(∑ j : g.CellIndex, g.cellCoefficient j * (g.cellData j).source f DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR)‖ ≤
      (x * V / S) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le g.hx
  have hN0 := Threshold.pos_of_quarter_le hN
  let G := fun j : g.CellIndex => NativeScales.cell_native_scales_M0 g s
    j.1.d j.1.d_mem j.1.left j.1.ell j.1.left_mem j.1.ell_mem j.1.negative
      j.2.1.val j.2.2.val j.2.1.property
  have hmodels := native_boxes_model_bound_M0 g.hx g.N_le_x (univ : Finset g.CellIndex)
    (fun j => g.cellData j) (fun j _ => G j) g.cellCoefficient (fun j _ => g.cellCoefficient_norm j)
    (Real.rpow_nonneg hx0.le (20 * IntervalMean.v)) (Nat.cast_nonneg Y)
    (fun j _ => le_rfl) (fun j _ => le_rfl) f hf hAux hWF Yphysical hYphysical hL hR hLR hratio hRY
  have hm : ‖(∑ j : g.CellIndex, g.cellCoefficient j * (g.cellData j).source f DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR)‖ ^ 2 ≤
      (Fintype.card g.CellIndex : ℝ) ^ 2 *
        (Threshold.spectralConstant * x ^ rootBoxPowerLoss * (x ^ (20 * IntervalMean.v)) ^ 14) *
          typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
            (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x Y := by
    simpa only [card_univ] using hmodels
  have hm2 : (2 * ‖(∑ j : g.CellIndex, g.cellCoefficient j * (g.cellData j).source f DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR)‖) ^ 2 ≤
      (2 * (Fintype.card g.CellIndex : ℝ)) ^ 2 *
        (Threshold.spectralConstant * x ^ rootBoxPowerLoss * (x ^ (20 * IntervalMean.v)) ^ 14) *
          typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
            (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x Y := by
    have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
    convert hh using 1 <;> ring
  have hp := rootBox_typeII_raw_half_payment g.hx s.region
    (show 0 < x / x ^ ν by positivity) (div_mul_cancel₀ x (Real.rpow_pos_of_pos hx0 ν).ne') rfl
    (Real.rpow_nonneg hx0.le (20 * IntervalMean.v))
    (Real.rpow_nonneg hx0.le (100 * IntervalMean.d + 50 * IntervalMean.v))
    (show 0 ≤ 2 * (Fintype.card g.CellIndex : ℝ) by positivity)
    (show 0 ≤ 2 * ‖(∑ j : g.CellIndex, g.cellCoefficient j * (g.cellData j).source f DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR)‖ by positivity)
    le_rfl le_rfl g.two_cellIndex_card_M0 s.ideal_short_upper s.height hm2
  rw [← s.short_power] at hp
  convert hp using 1 <;> ring

end
end Erdos287.ClassicalDI.SharedShort
