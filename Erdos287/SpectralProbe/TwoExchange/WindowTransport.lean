import Erdos287.SpectralProbe.TwistEnvelopeScale
import Erdos287.SpectralProbe.ExchangeCostArithmetic
import Erdos287.SpectralProbe.ExchangeBudget.Pointwise

/-! Transport of the actual eighteen spectral windows between the two exchange scales. -/

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

open Set

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem second_exchange_envelope_of_first_bounds {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hfirst : ∀ (i : Fin 18) (t : ℝ),
      exceptionalRealMean ((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)) U
          (((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)) ^ (57 / 32 : ℝ) / P)
          I (spectralTwist a t) hn0 ≤
        Real.exp 1100000 * (1 + Real.log (2 * ((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)))) *
          ((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)) * ExchangeBudget.coefficientMass I a) :
    exceptionalDyadicTwistSup (L ^ (15 / 16 : ℝ)) U (L ^ (31 / 16 : ℝ) / P) I a hn0 ≤
      Real.exp 1200000 * (1 + Real.log (2 * L)) * L * ExchangeBudget.coefficientMass I a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hC0 : 0 < L ^ (15 / 16 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hC1 : 1 ≤ L ^ (15 / 16 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hCL : L ^ (15 / 16 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (15 / 16 : ℝ) ≤ 1)
  have hR1 : 1 ≤ L ^ (137 / 512 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hlog0 : 0 ≤ 1 + Real.log (2 * L) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * L by linarith)
    linarith
  have hA := ExchangeBudget.coefficientMass_nonneg I a
  have hconst : (18 : ℝ) * 2 ^ 17 ≤ Real.exp 100000 := by
    exact (by norm_num : (18 : ℝ) * 2 ^ 17 ≤ 2 * (3 + 100000000000000)).trans exchange_large_constant
  apply csSup_le (range_nonempty _)
  rintro _ ⟨⟨i, t⟩, rfl⟩
  let L' := (2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)
  have hpow1 : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have hpow17 : (2 : ℝ) ^ i.val ≤ 2 ^ 17 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL'lower : L ^ (15 / 16 : ℝ) ≤ L' := by dsimp [L']; nlinarith
  have hL'1 : 1 ≤ L' := hC1.trans hL'lower
  have hL'0 : 0 < L' := zero_lt_one.trans_le hL'1
  have hL'upper : L' ≤ (2 : ℝ) ^ 17 * L ^ (15 / 16 : ℝ) :=
    mul_le_mul_of_nonneg_right hpow17 hC0.le
  have hL'L : L' ≤ (2 : ℝ) ^ 17 * L := hL'upper.trans
    (mul_le_mul_of_nonneg_left hCL (by positivity))
  have hlog := exchange_dyadic_logarithm hL hL'0 hL'L
  have hlog'0 : 0 ≤ 1 + Real.log (2 * L') := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * L' by linarith)
    linarith
  have hY1 : 0 < L' ^ (57 / 32 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hL'0 _) hP0
  have hY2 : 0 < L ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  have hratio := second_exchange_weight_ratio hL hP0 hL'lower
  have hg : (max 1 ((L ^ (31 / 16 : ℝ) / P) / (L' ^ (57 / 32 : ℝ) / P))) ^ (7 / 32 : ℝ) ≤
      (L ^ (137 / 512 : ℝ)) ^ (7 / 32 : ℝ) :=
    Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) (max_le hR1 hratio) (by norm_num)
  have hscale := exceptionalRealMean_scale L' U hY1 hY2 I (spectralTwist a t) hn0
  calc
    _ ≤ (max 1 ((L ^ (31 / 16 : ℝ) / P) / (L' ^ (57 / 32 : ℝ) / P))) ^ (7 / 32 : ℝ) *
        exceptionalRealMean L' U (L' ^ (57 / 32 : ℝ) / P) I (spectralTwist a t) hn0 := hscale
    _ ≤ (L ^ (137 / 512 : ℝ)) ^ (7 / 32 : ℝ) *
        (Real.exp 1100000 * (1 + Real.log (2 * L')) * L' * ExchangeBudget.coefficientMass I a) :=
      mul_le_mul hg (hfirst i t)
        (exceptionalRealMean_nonneg L' U hY1.le I (spectralTwist a t) hn0) (by positivity)
    _ ≤ (L ^ (137 / 512 : ℝ)) ^ (7 / 32 : ℝ) *
        (Real.exp 1100000 * (18 * (1 + Real.log (2 * L))) *
          ((2 : ℝ) ^ 17 * L ^ (15 / 16 : ℝ)) * ExchangeBudget.coefficientMass I a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hA
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      · exact hL'upper
      · exact hL'0.le
      · positivity
    _ = ((18 * (2 : ℝ) ^ 17) * Real.exp 1100000 *
        (1 + Real.log (2 * L)) * ExchangeBudget.coefficientMass I a) *
          (L ^ (15 / 16 : ℝ) * (L ^ (137 / 512 : ℝ)) ^ (7 / 32 : ℝ)) := by ring
    _ ≤ ((18 * (2 : ℝ) ^ 17) * Real.exp 1100000 *
        (1 + Real.log (2 * L)) * ExchangeBudget.coefficientMass I a) * L :=
      mul_le_mul_of_nonneg_left (second_exchange_power_saving hL) (by positivity)
    _ ≤ (Real.exp 100000 * Real.exp 1100000) *
        ((1 + Real.log (2 * L)) * L * ExchangeBudget.coefficientMass I a) := by
      have hh := mul_le_mul_of_nonneg_right hconst
        (show 0 ≤ Real.exp 1100000 * (1 + Real.log (2 * L)) * L *
          ExchangeBudget.coefficientMass I a by positivity)
      convert hh using 1 <;> ring
    _ = _ := by rw [← Real.exp_add]; norm_num; ring

end
end Erdos287.SpectralProbe.TwoExchange
