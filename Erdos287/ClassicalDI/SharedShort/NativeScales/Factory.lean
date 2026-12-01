import Erdos287.ClassicalDI.SharedShort.NativeScales.CellBounds
import Erdos287.ClassicalDI.SharedShort.NativeScales.PeriodCaps

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {a m S V H Y : ℕ} {β : ℕ → ℂ}
  (g : Context A e N x M Aux WF hN a m S V H Y β)
  {θ ξ ν ρ : ℝ} (s : ContextScales g θ ξ ν ρ)
  (d : ℕ) (hd : d ∈ Icc 1 (gcdBound x)) (dL ell : ℕ+)
  (hdL : (dL : ℕ) ∈ d.divisors) (hell : (ell : ℕ) ∈ Icc 1 (cutoffBound x * cutoffBound x))
  (negative : Bool)
local notation "D" => g.supportData d hd dL ell hdL hell negative
include s

/-- Uniform geometry for every actual active-period cell of the original fixed source. -/
def cell_native_scales_M0 (cp tj : ℕ) (hc : cp ∈ (D).Ps.image (D).periodIndex) :
    NativeBoxScales ((D).cell cp tj) θ ξ ν ρ where
  b := x ^ (20 * IntervalMean.v)
  c := x ^ (100 * IntervalMean.d + 50 * IntervalMean.v)
  b_one := NativeScales.b_one g.hx
  b_cap := le_rfl
  c_nonneg := Real.rpow_nonneg (Threshold.pos_of_quarter_le g.hx).le _
  c_cap := le_rfl
  fourier_modulus := rfl
  U_cap := cell_U_cap g s d hd dL ell hdL hell negative cp tj hc
  pair_card := cell_pair_cap g s d hd dL ell hdL hell negative cp tj
  m_card := cell_m_card g s d hd dL ell hdL hell negative cp tj
  t_card := cell_t_card g s d hd dL ell hdL hell negative cp tj
  period_cap := cell_period_cap g s d hd dL ell hdL hell negative cp tj
  Q_node := by
    change ((2 ^ a : ℕ) : ℝ) ≤ _
    rw [s.aux_power]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Threshold.pos_of_quarter_le g.hx).le _)
      (NativeScales.b_one g.hx)
  R_node := by
    rw [s.main_quotient_power]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Threshold.pos_of_quarter_le g.hx).le _)
      (NativeScales.b_one g.hx)
  V_node := cell_V_cap g s d hd dL ell hdL hell negative cp tj
  K_node := cell_K_cap g s d hd dL ell hdL hell negative cp tj
  height := s.height

@[simp] theorem cell_native_scales_b (cp tj : ℕ) (hc : cp ∈ (D).Ps.image (D).periodIndex) :
    (cell_native_scales_M0 g s d hd dL ell hdL hell negative cp tj hc).b =
      x ^ (20 * IntervalMean.v) := rfl

@[simp] theorem cell_native_scales_c (cp tj : ℕ) (hc : cp ∈ (D).Ps.image (D).periodIndex) :
    (cell_native_scales_M0 g s d hd dL ell hdL hell negative cp tj hc).c =
      x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := rfl

/-- The actual finite period/t family receives the same uniform factory. -/
def context_cell_scales_M0 :
    ∀ cp ∈ (D).Ps.image (D).periodIndex, ∀ tj ∈ (D).Ts.image (fun t : ℕ+ => Nat.log 2 (t : ℕ)),
      NativeBoxScales ((D).cell cp tj) θ ξ ν ρ :=
  fun cp hc tj _ => cell_native_scales_M0 g s d hd dL ell hdL hell negative cp tj hc

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
