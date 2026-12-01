import Erdos287.ClassicalDI.SharedShort.NativeBoxScales

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S : ℕ}
  {beta : ℕ → ℂ} {ι : Type*} [DecidableEq ι]
  {d : ι → ℕ} {dL dR ell : ι → ℕ+} {sign : ι → ℤ}

/-- Actual finite kernel boxes are summed before the Type II normalization. -/
theorem native_boxes_model_bound_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hNx : N ≤ x)
    (I : Finset ι)
    (B : ∀ i, BoxData A e N x Aux WF hN auxBlock mainBlock S beta (d i) (dL i) (dR i) (ell i) (sign i))
    {θ ξ ν ρ : ℝ} (g : ∀ i ∈ I, NativeBoxScales (B i) θ ξ ν ρ)
    (a : ι → ℂ) (ha : ∀ i ∈ I, ‖a i‖ ≤ 1)
    {b H : ℝ} (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hbi : ∀ i (hi : i ∈ I), (g i hi).b ≤ b) (hHi : ∀ i ∈ I, ((B i).Y : ℝ) ≤ H)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (Yphysical : ℕ) (hYphysical : 0 < Yphysical)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRY : R ≤ 2 * Yphysical) :
    ‖∑ i ∈ I, a i * (B i).source f DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR‖ ^ 2 ≤
      (I.card : ℝ) ^ 2 * (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) *
        typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
          (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x H := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  let Z := fun i => (B i).source f DICutoff.order
    (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR
  let E := Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14 *
    typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
      (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x H
  have hi (i : ι) (hi : i ∈ I) : ‖a i * Z i‖ ^ 2 ≤ E := by
    have hn : ‖a i * Z i‖ ≤ ‖Z i‖ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)).trans_eq (one_mul _)
    apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    have hs := native_box_model_bound_M0 hx hNx (B i) (g i hi) f hf hAux hWF
      Yphysical hYphysical hL hR hLR hratio hRY
    apply hs.trans
    dsimp only [E]
    have hbp := pow_le_pow_left₀ (zero_le_one.trans (g i hi).b_one) (hbi i hi) 14
    have hm0 : 0 ≤ typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
        (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x (B i).Y := by
      unfold typeIIModel typeIIPrefactor typeIISource
      positivity
    have hHi' := hHi i hi
    have hmono : typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
        (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x (B i).Y ≤
          typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
            (x / x ^ ν) (x ^ ν / x ^ (ξ - ρ)) x H := by
      unfold typeIIModel typeIIPrefactor typeIISource
      gcongr
    exact mul_le_mul (mul_le_mul_of_nonneg_left hbp (by positivity)) hmono hm0 (by positivity)
  apply (norm_sum_sq_le_card_energy I (fun i => a i * Z i)).trans
  calc
    _ ≤ (I.card : ℝ) * ∑ _i ∈ I, E :=
      mul_le_mul_of_nonneg_left (sum_le_sum hi) (Nat.cast_nonneg _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, E]; ring

/-- The complete finite original-root box sum has the actual HB short-length relative bound. -/
theorem native_boxes_relative_bound_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hNx : N ≤ x)
    (I : Finset ι)
    (B : ∀ i, BoxData A e N x Aux WF hN auxBlock mainBlock S beta (d i) (dL i) (dR i) (ell i) (sign i))
    {θ ξ ν ρ : ℝ} (g : ∀ i ∈ I, NativeBoxScales (B i) θ ξ ν ρ)
    (hregion : TypeIIRegion θ ξ ν ρ) (a : ι → ℂ) (ha : ∀ i ∈ I, ‖a i‖ ≤ 1)
    {b c H Vraw : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hbX : b ≤ x ^ (20 * IntervalMean.v)) (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hcard : (I.card : ℝ) ≤ x ^ (100 * IntervalMean.v)) (hVraw : x ^ ν ≤ 2 * Vraw)
    (hbi : ∀ i (hi : i ∈ I), (g i hi).b ≤ b) (hHi : ∀ i ∈ I, ((B i).Y : ℝ) ≤ H)
    (hheight : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / (x / x ^ ν) + (x ^ θ) ^ 2))
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (Yphysical : ℕ) (hYphysical : 0 < Yphysical)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L)
    (hRY : R ≤ 2 * Yphysical) :
    ‖∑ i ∈ I, a i * (B i).source f DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hYphysical) hL hR‖ ≤
      (x * Vraw / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  apply rootBox_typeII_raw_payment hx hregion (by positivity)
    (div_mul_cancel₀ x (Real.rpow_pos_of_pos hx0 ν).ne') rfl hb hc (Nat.cast_nonneg _) (norm_nonneg _)
    hbX hcX hcard hVraw hheight
  exact native_boxes_model_bound_M0 hx hNx I B g a ha hb hH hbi hHi f hf hAux hWF
    Yphysical hYphysical hL hR hLR hratio hRY

end
end Erdos287.ClassicalDI.SharedShort
