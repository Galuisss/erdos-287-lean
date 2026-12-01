import Erdos287.ClassicalDI.SharedShort.FixedGeometry
import Erdos287.ClassicalDI.SharedShort.NativeBoxBound
import Erdos287.ClassicalDI.SharedShort.NodeSource
import Erdos287.ClassicalDI.SharedShort.Mellin
import Erdos287.ClassicalDI.SharedShort.FourierModulus
import Erdos287.ClassicalDI.SharedShort.RootPayment

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S : ℕ}
  {beta : ℕ → ℂ} {d : ℕ} {dL dR ell : ℕ+} {sign : ℤ}

/-- Comparison of an original finite source box with the actual ideal Type II lengths. -/
structure NativeBoxScales
    (B : BoxData A e N x Aux WF hN auxBlock mainBlock S beta d dL dR ell sign)
    (θ ξ ν ρ : ℝ) where
  b : ℝ
  c : ℝ
  b_one : 1 ≤ b
  b_cap : b ≤ x ^ (20 * IntervalMean.v)
  c_nonneg : 0 ≤ c
  c_cap : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v)
  fourier_modulus : B.qF = firstCompletionModulus x
  U_cap : B.U ≤ b * (x / x ^ ν) /
    (nativeFixedModulus A e * (x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ))
  pair_card : (B.Ps.card : ℝ) ≤ b * (x ^ θ) ^ 2 * (x ^ ρ) ^ 2
  m_card : (B.Ms.card : ℝ) ≤ b * x ^ ν
  t_card : (B.Ts.card : ℝ) ≤ b * (x ^ ν / x ^ (ξ - ρ))
  period_cap : B.Jmax ≤ b * nativeFixedModulus A e * (x ^ θ) ^ 2
  Q_node : (B.Q : ℝ) ≤ b * x ^ θ
  R_node : (2 : ℝ) ^ mainBlock / S ≤ b * x ^ ρ
  V_node : (B.V : ℝ) ≤ b * x ^ ν
  K_node : (B.Kt : ℝ) ≤ b * (x ^ ν / x ^ (ξ - ρ))
  height : (B.Y : ℝ) ≤ c *
    ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / (x / x ^ ν) + (x ^ θ) ^ 2)

/-- Mellin and interval-Fourier costs are concretely paid for the original native box. -/
theorem native_box_model_bound_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hNx : N ≤ x)
    (B : BoxData A e N x Aux WF hN auxBlock mainBlock S beta d dL dR ell sign)
    {θ ξ ν ρ : ℝ} (g : NativeBoxScales B θ ξ ν ρ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (Yphysical : ℕ) (hYphysical : 0 < Yphysical)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRY : R ≤ 2 * Yphysical) :
    ‖B.source f DICutoff.order (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ rootBoxPowerLoss * g.b ^ 14 *
        typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
          (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x B.Y := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hN0 := Threshold.pos_of_quarter_le hN
  have hF : 0 < nativeFixedModulus A e := by
    unfold nativeFixedModulus
    exact_mod_cast B.window.F_pos
  have hMellinN := actual_mellin_mass_M0 hN Yphysical hYphysical hL hR hLR hratio hRY
  have hMellinX := hMellinN.trans (Real.rpow_le_rpow hN0.le hNx
    (by norm_num [typeISmoothingExponent, IntervalMean.v]))
  have hlog : 3 + 2 * Real.log B.qF ≤ x ^ IntervalMean.v := by
    rw [g.fourier_modulus]
    exact firstCompletionModulus_log_M0 hx
  have hlog0 : 0 ≤ 3 + 2 * Real.log B.qF := by
    have hq : (1 : ℝ) ≤ B.qF := by exact_mod_cast B.qF_pos
    have hl := Real.log_nonneg hq
    linarith
  have hMV : (x / x ^ ν) * x ^ ν = x := div_mul_cancel₀ x (Real.rpow_pos_of_pos hx0 ν).ne'
  have hsource := native_box_source_bound_M0 hx hNx B f hf hAux hWF DICutoff.order
    (typeILongWidth_pos hN0 hYphysical) hL hR
  apply hsource.trans
  exact rootBox_scalar_general_node_compare hx0 hNx hN0.le
    (Real.rpow_pos_of_pos hx0 θ) (Real.rpow_pos_of_pos hx0 ρ)
    (Real.rpow_pos_of_pos hx0 (ξ - ρ)) hF (by positivity) (by positivity) (by positivity) g.b_one
    B.U_nonneg (typeIISharedMellinMass_nonneg _ _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) B.Jmax_nonneg hlog0
    g.U_cap hMellinX g.pair_card g.m_card g.t_card le_rfl g.period_cap hlog hMV
    (Nat.cast_nonneg _) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    g.Q_node g.R_node g.V_node g.K_node

/-- Actual native-root source, classical same-B PSD, and the Type II region close at M0. -/
theorem native_box_relative_bound_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hNx : N ≤ x)
    (B : BoxData A e N x Aux WF hN auxBlock mainBlock S beta d dL dR ell sign)
    {θ ξ ν ρ : ℝ} (g : NativeBoxScales B θ ξ ν ρ) (hregion : TypeIIRegion θ ξ ν ρ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (Yphysical : ℕ) (hYphysical : 0 < Yphysical)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRY : R ≤ 2 * Yphysical) :
    ‖B.source f DICutoff.order (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR‖ ≤
      (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  apply rootBox_typeII_fourteen_payment hx hregion (by positivity)
    (div_mul_cancel₀ x (Real.rpow_pos_of_pos hx0 ν).ne') rfl
    (zero_le_one.trans g.b_one) g.c_nonneg (norm_nonneg _) g.b_cap g.c_cap g.height
  exact native_box_model_bound_M0 hx hNx B g f hf hAux hWF Yphysical hYphysical hL hR hLR hratio hRY

end
end Erdos287.ClassicalDI.SharedShort
