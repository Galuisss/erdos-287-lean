module

public import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Payment.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

def typeISecondPaymentGainSq (Q R S : ℝ) : ℝ :=
  max 1 ((S ^ 2 * R ^ 2 / (Q * R ^ 2) ^ (31 / 16 : ℝ)) ^ (7 / 32 : ℝ))

def typeISecondPaymentShape (Q R S x M : ℝ) : ℝ :=
  (Q ^ 8 * R ^ 4 * S / (x * M)) * typeISecondPaymentGainSq Q R S

theorem typeISecondPayment_shape_rpow {x θ ξ ρ m : ℝ} (hx : 0 < x) :
    typeISecondPaymentShape (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) x (x ^ m) =
      max (x ^ typeISecondPaymentRegularExponent θ ξ ρ m)
        (x ^ typeISecondPaymentSwitchedExponent θ ξ ρ m) := by
  have hb : (x ^ θ) ^ (8 : ℕ) * (x ^ ρ) ^ (4 : ℕ) * x ^ (ξ - ρ) / (x * x ^ m) =
      x ^ typeISecondPaymentRegularExponent θ ξ ρ m := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
    rw [show x * x ^ m = x ^ (1 + m) by rw [Real.rpow_add hx, Real.rpow_one], ← Real.rpow_sub hx]
    congr 1
    unfold typeISecondPaymentRegularExponent
    ring
  have hg : (((x ^ (ξ - ρ)) ^ (2 : ℕ) * (x ^ ρ) ^ (2 : ℕ)) /
      (x ^ θ * (x ^ ρ) ^ (2 : ℕ)) ^ (31 / 16 : ℝ)) ^ (7 / 32 : ℝ) =
      x ^ ((7 / 32) * (2 * (ξ - ρ) + 2 * ρ - (31 / 16) * (θ + 2 * ρ))) := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add hx,
      ← Real.rpow_mul hx.le, ← Real.rpow_sub hx, ← Real.rpow_mul hx.le]
    congr 1
    ring
  unfold typeISecondPaymentShape typeISecondPaymentGainSq
  rw [hb, hg, mul_max_of_nonneg _ _ (Real.rpow_nonneg hx.le _), mul_one, ← Real.rpow_add hx]
  rfl

theorem typeISecondPayment_shape_power_bound {x θ ξ ρ m : ℝ}
    (hx : 1 ≤ x) (hc : TypeISecondPaymentRegion θ ξ ρ m) :
    typeISecondPaymentShape (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) x (x ^ m) ≤ x ^ (-(1 / 2500 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  rw [typeISecondPayment_shape_rpow hx0]
  obtain ⟨hr, hs⟩ := typeISecondPayment_exponent_margin hc
  exact max_le (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hx hs)

theorem typeISecondPayment_shape_mono_short {Q R S S' x M : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 ≤ S) (hSS : S ≤ S') (hx : 0 < x) (hM : 0 < M) :
    typeISecondPaymentShape Q R S x M ≤ typeISecondPaymentShape Q R S' x M := by
  have hS' : 0 ≤ S' := hS.trans hSS
  unfold typeISecondPaymentShape typeISecondPaymentGainSq
  gcongr

theorem typeISecondPayment_shape_mono_long {Q R S x M M' : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : 0 < x)
    (hM : 0 < M) (hMM : M ≤ M') :
    typeISecondPaymentShape Q R S x M' ≤ typeISecondPaymentShape Q R S x M := by
  unfold typeISecondPaymentShape
  apply mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hx hM) (mul_le_mul_of_nonneg_left hMM hx.le)

theorem typeISecondPayment_shape_double_short {Q R S x M : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 ≤ S) (hx : 0 < x) (hM : 0 < M) :
    typeISecondPaymentShape Q R (2 * S) x M ≤ 8 * typeISecondPaymentShape Q R S x M := by
  let A := S ^ 2 * R ^ 2 / (Q * R ^ 2) ^ (31 / 16 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h4 : (4 : ℝ) ^ (7 / 32 : ℝ) ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (7 / 32 : ℝ) ≤ 1)
  have hg : typeISecondPaymentGainSq Q R (2 * S) ≤ 4 * typeISecondPaymentGainSq Q R S := by
    have he : (2 * S) ^ 2 * R ^ 2 / (Q * R ^ 2) ^ (31 / 16 : ℝ) = 4 * A := by dsimp [A]; ring
    unfold typeISecondPaymentGainSq
    rw [he, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hA]
    apply max_le
    · exact (by norm_num : (1 : ℝ) ≤ 4).trans (by nlinarith [le_max_left (1 : ℝ) (A ^ (7 / 32 : ℝ))])
    · exact mul_le_mul h4 (le_max_right _ _) (by positivity) (by norm_num)
  unfold typeISecondPaymentShape
  calc
    _ ≤ (Q ^ 8 * R ^ 4 * (2 * S) / (x * M)) * (4 * typeISecondPaymentGainSq Q R S) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

theorem typeISecondPayment_rpow_log_ratio {x R : ℝ} (hx : 1 < x) (hR : 0 < R) :
    x ^ (Real.log R / Real.log x) = R := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
  rw [show Real.log x * (Real.log R / Real.log x) = Real.log R by
    field_simp [(Real.log_pos hx).ne']]
  exact Real.exp_log hR

end

end Erdos287.PairPrimeMoment
